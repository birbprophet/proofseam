import {
  computeTraceDiffReceiptDigest,
  decodeTraceDiffReceipt,
  encodeTraceJson,
  TRACE_SEAMS_SCHEMA_VERSION,
  type TraceDiffReceipt,
  traceDiffReceiptProblems,
  type TraceFieldTolerance,
  type TraceSeamAuditReport,
  type TraceSeamRefusal,
  type TraceSeamRefusalReason,
  type TraceSeamRequirement,
  type TraceTolerance,
} from "@proofseam/contract";
import * as Arr from "effect/Array";
import { dual } from "effect/Function";
import * as Option from "effect/Option";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as Str from "effect/String";

const MAX_RENDERED_VALUE = 160;
const GLOBAL_SEAM = "*";

const baseOf = (t: TraceTolerance): TraceFieldTolerance => {
  if (t.mode === "exact") return { mode: "exact" };
  if (t.mode === "abs") return { mode: "abs", epsilon: t.epsilon };
  return t.precision === undefined
    ? { mode: "ulp", maxUlps: t.maxUlps }
    : { mode: "ulp", maxUlps: t.maxUlps, precision: t.precision };
};

const coversPath = (prefix: string, fieldPath: string): boolean =>
  fieldPath === prefix ||
  Str.startsWith(`${prefix}.`)(fieldPath) ||
  Str.startsWith(`${prefix}[`)(fieldPath);

export const toleranceAt = (i: {
  readonly tolerance: TraceTolerance;
  readonly fieldPath: string;
}): TraceFieldTolerance => {
  const { tolerance, fieldPath } = i;
  const overrides = tolerance.fieldTolerances ?? {};
  const best = Arr.reduce(
    Rec.keys(overrides),
    Option.none<string>(),
    (acc, k) =>
      coversPath(k, fieldPath) &&
      (Option.isNone(acc) || k.length > acc.value.length)
        ? Option.some(k)
        : acc
  );
  return Option.match(best, {
    onNone: () => baseOf(tolerance),
    onSome: (k) => overrides[k] ?? baseOf(tolerance),
  });
};

const fieldAtLeastAsStrict = (
  candidate: TraceFieldTolerance,
  required: TraceFieldTolerance
): boolean => {
  if (candidate.mode === "exact") return true;
  if (required.mode === "exact") return false;
  if (candidate.mode === "ulp" && required.mode === "ulp")
    return (
      (candidate.precision ?? "f64") === (required.precision ?? "f64") &&
      candidate.maxUlps <= required.maxUlps
    );
  if (candidate.mode === "abs" && required.mode === "abs")
    return candidate.epsilon <= required.epsilon;
  return false;
};

const toleranceAtLeastAsStrictImpl = (
  candidate: TraceTolerance,
  required: TraceTolerance
): boolean => {
  const prefixes = Arr.dedupe([
    ...Rec.keys(candidate.fieldTolerances ?? {}),
    ...Rec.keys(required.fieldTolerances ?? {}),
  ]);
  return (
    fieldAtLeastAsStrict(baseOf(candidate), baseOf(required)) &&
    Arr.every(prefixes, (p) =>
      fieldAtLeastAsStrict(
        toleranceAt({ tolerance: candidate, fieldPath: p }),
        toleranceAt({ tolerance: required, fieldPath: p })
      )
    )
  );
};

const refusal = (
  seamId: string,
  reason: TraceSeamRefusalReason,
  message: string
): TraceSeamRefusal => ({ seamId, reason, message });

const receiptRefusals = (
  req: TraceSeamRequirement,
  r: TraceDiffReceipt,
  live: ReadonlyMap<string, string>
): ReadonlyArray<TraceSeamRefusal> => {
  const id = req.seamId;
  const out: Array<TraceSeamRefusal> = [];
  if (
    r.referenceEntrypoint !== req.referenceEntrypoint ||
    r.portEntrypoint !== req.portEntrypoint
  )
    out.push(
      refusal(
        id,
        "entrypoint-mismatch",
        `receipt binds ${r.referenceEntrypoint} -> ${r.portEntrypoint}, manifest requires ${req.referenceEntrypoint} -> ${req.portEntrypoint}`
      )
    );
  const checkDigest = (
    entry: string,
    digest: string,
    reason: "stale-reference-digest" | "stale-port-digest"
  ) => {
    const now = live.get(entry);
    if (now === undefined)
      out.push(
        refusal(
          id,
          "unbound-entrypoint",
          `no live digest for entrypoint ${entry}`
        )
      );
    else if (now !== digest)
      out.push(
        refusal(id, reason, `${entry} changed: receipt ${digest}, live ${now}`)
      );
  };
  checkDigest(
    req.referenceEntrypoint,
    r.referenceDigest,
    "stale-reference-digest"
  );
  checkDigest(req.portEntrypoint, r.portDigest, "stale-port-digest");
  if (r.verdict !== "equivalent")
    out.push(
      refusal(id, "verdict-not-equivalent", `receipt verdict is ${r.verdict}`)
    );
  if (r.ticksChecked < req.minTicks)
    out.push(
      refusal(
        id,
        "insufficient-ticks",
        `receipt checked ${String(r.ticksChecked)} ticks, manifest requires ${String(req.minTicks)}`
      )
    );
  if (!toleranceAtLeastAsStrictImpl(r.tolerance, req.tolerance))
    out.push(
      refusal(
        id,
        "tolerance-weakened",
        `receipt tolerance ${encodeTraceJson(r.tolerance)} is weaker than ${encodeTraceJson(req.tolerance)}`
      )
    );
  return out;
};

const auditTraceSeamCoverageImpl = (
  requirements: ReadonlyArray<TraceSeamRequirement>,
  receipts: ReadonlyArray<unknown>,
  live: ReadonlyMap<string, string>
): TraceSeamAuditReport => {
  const refusals: Array<TraceSeamRefusal> = [];
  if (requirements.length === 0)
    refusals.push(
      refusal(GLOBAL_SEAM, "empty-manifest", "manifest declares no trace seams")
    );
  const seen = new Set<string>();
  for (const req of requirements) {
    if (seen.has(req.seamId))
      refusals.push(
        refusal(req.seamId, "duplicate-seam", "seam declared more than once")
      );
    seen.add(req.seamId);
  }
  const intact: Array<TraceDiffReceipt> = [];
  for (const [i, raw] of receipts.entries()) {
    const dec = decodeTraceDiffReceipt(raw);
    if (Result.isFailure(dec)) {
      refusals.push(
        refusal(
          GLOBAL_SEAM,
          "malformed-receipt",
          `receipt ${String(i)}: ${dec.failure.message}`
        )
      );
      continue;
    }
    const r = dec.success;
    if (computeTraceDiffReceiptDigest(r) !== r.receiptDigest) {
      refusals.push(
        refusal(
          r.seamId,
          "tampered-digest",
          `receipt ${String(i)} digest does not match its content`
        )
      );
      continue;
    }
    const problems = traceDiffReceiptProblems(r);
    if (problems.length > 0) {
      refusals.push(
        refusal(r.seamId, "inconsistent-receipt", Arr.join(problems, "; "))
      );
      continue;
    }
    intact.push(r);
  }
  const passed: Array<string> = [];
  for (const req of Arr.dedupeWith(
    requirements,
    (a, b) => a.seamId === b.seamId
  )) {
    const candidates = Arr.filter(intact, (r) => r.seamId === req.seamId);
    if (candidates.length === 0) {
      refusals.push(
        refusal(
          req.seamId,
          "missing-receipt",
          "no intact receipt binds this seam"
        )
      );
      continue;
    }
    const perReceipt = Arr.map(candidates, (r) =>
      receiptRefusals(req, r, live)
    );
    if (Arr.some(perReceipt, (rs) => rs.length === 0)) passed.push(req.seamId);
    else
      refusals.push(
        ...Arr.dedupeWith(
          Arr.flatten(perReceipt),
          (a, b) => a.reason === b.reason && a.message === b.message
        )
      );
  }
  return {
    schemaVersion: TRACE_SEAMS_SCHEMA_VERSION,
    ok: refusals.length === 0,
    seamsChecked: requirements.length,
    passedSeams: passed,
    refusals,
  };
};

const code = (raw: string): string =>
  `\`${Str.replaceAll("|", "\\|")(Str.replaceAll("`", "'")(Str.replaceAll(/\r?\n/gu, " ")(raw)))}\``;

const shortValue = (present: boolean, v: unknown): string => {
  if (!present) return "(missing)";
  const s = encodeTraceJson(v);
  const clipped =
    s.length > MAX_RENDERED_VALUE
      ? `${Str.slice(0, MAX_RENDERED_VALUE)(s)}...`
      : s;
  return code(clipped);
};

const describeBase = (t: TraceTolerance): string => {
  if (t.mode === "exact") return "exact";
  if (t.mode === "abs") return `abs:${String(t.epsilon)}`;
  return `ulp:${String(t.maxUlps)}${t.precision === "f32" ? " (f32)" : ""}`;
};

const describeTolerance = (t: TraceTolerance): string => {
  const n = Rec.keys(t.fieldTolerances ?? {}).length;
  const base = describeBase(t);
  return n === 0 ? base : `${base} + ${String(n)} field overrides`;
};

export const formatTraceDiffMarkdown = (r: TraceDiffReceipt): string => {
  const head = `### Proofseam Trace Diff: \`${Str.toUpperCase(r.verdict)}\``;
  const meta = `Seam: ${code(r.seamId)} | Ticks checked: \`${String(r.ticksChecked)}\` (min \`${String(r.expectedMinTicks)}\`) | Tolerance: \`${describeTolerance(r.tolerance)}\``;
  const sides = `Reference: ${code(r.referenceEntrypoint)} (\`${r.referenceDigest}\`)\nPort: ${code(r.portEntrypoint)} (\`${r.portDigest}\`)`;
  const d = r.firstDivergence;
  const foot = `Receipt: \`${r.receiptDigest}\``;
  if (d === null) {
    const why =
      r.verdict === "equivalent"
        ? "No divergence."
        : `Only ${String(r.ticksChecked)} ticks were checked; ${String(r.expectedMinTicks)} are required.`;
    return Arr.join([head, meta, sides, why, foot], "\n\n");
  }
  const deltas = Arr.join(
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
  const table = Arr.join(
    [
      `| Side | Value |`,
      `| --- | --- |`,
      `| Reference | ${shortValue(d.refValue !== undefined, d.refValue)} |`,
      `| Port | ${shortValue(d.portValue !== undefined, d.portValue)} |`,
    ],
    "\n"
  );
  const first = `**First divergence** at tick \`${String(d.tick)}\`, phase \`${d.phase}\`, field ${code(d.fieldPath)}\n${code(d.message)}`;
  return Arr.join(
    [
      head,
      meta,
      sides,
      first,
      table,
      ...(deltas === "" ? [] : [deltas]),
      `Minimal failing prefix: \`${String(d.minimalPrefixLength)}\` steps`,
      foot,
    ],
    "\n\n"
  );
};

export const formatTraceDiffText = (r: TraceDiffReceipt): string => {
  const d = r.firstDivergence;
  const lines = [
    `trace-diff: ${r.seamId} ${r.verdict} after ${String(r.ticksChecked)} ticks (min ${String(r.expectedMinTicks)}, tolerance ${describeTolerance(r.tolerance)})`,
    ...(d === null
      ? []
      : [
          `  first divergence: tick ${String(d.tick)} ${d.phase} ${d.fieldPath}`,
          `  reference: ${d.refValue !== undefined ? encodeTraceJson(d.refValue) : "(missing)"}`,
          `  port: ${d.portValue !== undefined ? encodeTraceJson(d.portValue) : "(missing)"}`,
          `  ${d.message}`,
        ]),
    `receipt: ${r.receiptDigest}`,
  ];
  return Arr.join(lines, "\n");
};

export const formatTraceAuditMarkdown = (a: TraceSeamAuditReport): string => {
  const head = `### Proofseam Trace Seams: \`${a.ok ? "PASS" : "REFUSED"}\`\nSeams: \`${String(a.seamsChecked)}\` | Passed: \`${String(a.passedSeams.length)}\``;
  if (a.refusals.length === 0) return head;
  const rows = Arr.map(
    a.refusals,
    (r) => `| ${code(r.seamId)} | \`${r.reason}\` | ${code(r.message)} |`
  );
  return `${head}\n\n| Seam | Refusal | Detail |\n| --- | --- | --- |\n${Arr.join(rows, "\n")}`;
};

export const formatTraceAuditText = (a: TraceSeamAuditReport): string =>
  Arr.join(
    [
      `trace-audit: ${a.ok ? "pass" : "refused"} (${String(a.passedSeams.length)}/${String(a.seamsChecked)} seams)`,
      ...Arr.map(a.refusals, (r) => `  ${r.seamId}: ${r.reason}: ${r.message}`),
    ],
    "\n"
  );

export const toleranceAtLeastAsStrict: {
  (required: TraceTolerance): (candidate: TraceTolerance) => boolean;
  (candidate: TraceTolerance, required: TraceTolerance): boolean;
} = dual(2, toleranceAtLeastAsStrictImpl);

export const auditTraceSeamCoverage: {
  (
    receipts: ReadonlyArray<unknown>,
    live: ReadonlyMap<string, string>
  ): (
    requirements: ReadonlyArray<TraceSeamRequirement>
  ) => TraceSeamAuditReport;
  (
    requirements: ReadonlyArray<TraceSeamRequirement>,
    receipts: ReadonlyArray<unknown>,
    live: ReadonlyMap<string, string>
  ): TraceSeamAuditReport;
} = dual(3, auditTraceSeamCoverageImpl);
