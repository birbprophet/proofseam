import * as A from "effect/Array";
import { dual } from "effect/Function";
import * as R from "effect/Record";
import * as Res from "effect/Result";
import * as S from "effect/String";

import {
  computeTraceDiffReceiptDigest as digestOf,
  decodeTraceDiffReceipt as decRec,
  encodeTraceJson as encJ,
  TRACE_SEAMS_SCHEMA_VERSION as VER,
  type TraceDiffReceipt,
  traceDiffReceiptProblems as probsOf,
  type TraceFieldTolerance as FTol,
  type TraceSeamAuditReport as Rep,
  type TraceSeamRefusal as Ref,
  type TraceSeamRefusalReason as Rsn,
  type TraceSeamRequirement as Req,
  type TraceTolerance as Tol,
} from "../contract/index.ts";
import { baseOf, toleranceAt } from "./trace-diff.ts";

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
const rf = (seamId: string, reason: Rsn, message: string): Ref => ({
  seamId,
  reason,
  message,
});

const recRefusals = (
  req: Req,
  r: TraceDiffReceipt,
  live: ReadonlyMap<string, string>
) => {
  const [id, out] = [req.seamId, [] as Array<Ref>];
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
  return out;
};

const auditImpl = (
  reqs: ReadonlyArray<Req>,
  receipts: ReadonlyArray<unknown>,
  live: ReadonlyMap<string, string>
): Rep => {
  const refusals: Array<Ref> = [];
  if (reqs.length === 0)
    refusals.push(
      rf("*", "empty-manifest", "manifest declares no trace seams")
    );
  const seen = new Set<string>();
  for (const req of reqs) {
    if (seen.has(req.seamId))
      refusals.push(
        rf(req.seamId, "duplicate-seam", "seam declared more than once")
      );
    seen.add(req.seamId);
  }
  const intact: Array<TraceDiffReceipt> = [];
  for (const [i, raw] of receipts.entries()) {
    const d = decRec(raw);
    if (Res.isFailure(d)) {
      refusals.push(
        rf(
          "*",
          "malformed-receipt",
          `receipt ${String(i)}: ${d.failure.message}`
        )
      );
      continue;
    }
    const r = d.success;
    if (digestOf(r) !== r.receiptDigest) {
      refusals.push(
        rf(
          r.seamId,
          "tampered-digest",
          `receipt ${String(i)} digest does not match its content`
        )
      );
      continue;
    }
    const ps = probsOf(r);
    if (ps.length > 0)
      refusals.push(rf(r.seamId, "inconsistent-receipt", A.join(ps, "; ")));
    else intact.push(r);
  }
  const passed: Array<string> = [];
  for (const req of A.dedupeWith(reqs, (a, b) => a.seamId === b.seamId)) {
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
  return {
    schemaVersion: VER,
    ok: refusals.length === 0,
    seamsChecked: reqs.length,
    passedSeams: passed,
    refusals,
  };
};

const code = (raw: string) =>
  `\`${S.replaceAll("|", "\\|")(S.replaceAll("`", "'")(S.replaceAll(/\r?\n/gu, " ")(raw)))}\``;
const sv = (v: unknown) => {
  if (v === undefined) return "(missing)";
  const s = encJ(v);
  return code(s.length > 160 ? `${S.slice(0, 160)(s)}...` : s);
};
const descTol = (t: Tol) => {
  let b = "exact";
  if (t.mode === "abs") b = `abs:${String(t.epsilon)}`;
  else if (t.mode === "ulp")
    b = `ulp:${String(t.maxUlps)}${t.precision === "f32" ? " (f32)" : ""}`;
  const n = R.keys(t.fieldTolerances ?? {}).length;
  return n === 0 ? b : `${b} + ${String(n)} field overrides`;
};

export const formatTraceDiffMarkdown = (r: TraceDiffReceipt): string => {
  const head = `### Proofseam Trace Diff: \`${S.toUpperCase(r.verdict)}\``;
  const meta = `Seam: ${code(r.seamId)} | Ticks checked: \`${String(r.ticksChecked)}\` (min \`${String(r.expectedMinTicks)}\`) | Tolerance: \`${descTol(r.tolerance)}\``;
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

export const formatTraceDiffText = (r: TraceDiffReceipt): string => {
  const d = r.firstDivergence;
  return A.join(
    [
      `trace-diff: ${r.seamId} ${r.verdict} after ${String(r.ticksChecked)} ticks (min ${String(r.expectedMinTicks)}, tolerance ${descTol(r.tolerance)})`,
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

export const formatTraceAuditMarkdown = (a: Rep): string => {
  const head = `### Proofseam Trace Seams: \`${a.ok ? "PASS" : "REFUSED"}\`\nSeams: \`${String(a.seamsChecked)}\` | Passed: \`${String(a.passedSeams.length)}\``;
  if (a.refusals.length === 0) return head;
  const rows = A.map(
    a.refusals,
    (r) => `| ${code(r.seamId)} | \`${r.reason}\` | ${code(r.message)} |`
  );
  return `${head}\n\n| Seam | Refusal | Detail |\n| --- | --- | --- |\n${A.join(rows, "\n")}`;
};
export const formatTraceAuditText = (a: Rep): string =>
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
} = dual(2, strictImpl);

export const auditTraceSeamCoverage: {
  (
    receipts: ReadonlyArray<unknown>,
    live: ReadonlyMap<string, string>
  ): (requirements: ReadonlyArray<Req>) => Rep;
  (
    requirements: ReadonlyArray<Req>,
    receipts: ReadonlyArray<unknown>,
    live: ReadonlyMap<string, string>
  ): Rep;
} = dual(3, auditImpl);
