import * as fs from "node:fs";
import * as path from "node:path";

import * as C from "@proofseam/core/contract";
import type * as W from "@proofseam/core/witness";
import * as A from "effect/Array";
import * as R from "effect/Result";
import * as T from "effect/String";

import { decJson, encJson, isRec } from "./cli-shared.ts";

type Err = { readonly code: "io" | "schema"; readonly message: string };
type Finding = { readonly key: string; readonly witnessHash: C.Sha256Digest };
type Entry = C.KnownViolationEntry;
type Ann = C.KnownViolationAnnotation;
type Res<X> = R.Result<X, Err>;
type Out = { readonly output: string; readonly exitCode: number };
type WitnessRes = Out & { readonly report?: W.WitnessReport | undefined };
type TraceRes = Out & { readonly traceDiff?: C.TraceDiffReceipt | undefined };

const parseRec = (s: string) => {
  const p = decJson(s);
  return R.isSuccess(p) && isRec(p.success) ? p.success : undefined;
};
export const extractKnownViolationsFlag = (
  av: ReadonlyArray<string>
): R.Result<
  { readonly args: ReadonlyArray<string>; readonly file?: string },
  string
> => {
  const pre = "--known-violations=";
  for (let i = 0; i < av.length; i += 1) {
    const a = av[i] ?? "";
    if (a === "--") break;
    const eq = T.startsWith(pre)(a);
    if (a !== "--known-violations" && !eq) continue;
    const file = eq ? T.slice(pre.length)(a) : av[i + 1];
    if (file === undefined || file === "" || (!eq && T.startsWith("--")(file)))
      return R.fail("Missing value: --known-violations");
    return R.succeed({
      args: [...av.slice(0, i), ...av.slice(i + (eq ? 1 : 2))],
      file,
    });
  }
  return R.succeed({ args: av });
};
export const loadKnownViolations = (i: {
  readonly file: string;
  readonly baseDir?: string | undefined;
}): Res<C.KnownViolationsManifest> => {
  const raw = R.try({
    try: () => fs.readFileSync(path.resolve(i.baseDir ?? ".", i.file), "utf8"),
    catch: () => undefined,
  });
  if (R.isFailure(raw))
    return R.fail({
      code: "io",
      message: `Known violations unreadable: ${i.file}`,
    });
  const dec = C.decodeKnownViolationsJson(raw.success);
  return R.isFailure(dec)
    ? R.fail({
        code: "schema",
        message: `Invalid known violations ${i.file}: ${dec.failure.message}`,
      })
    : R.succeed(dec.success);
};
const witHash = (f: W.DeclFinding) =>
  C.sha256Digest(
    C.canonicalJson({
      name: f.name,
      kind: f.kind,
      direction: f.direction,
      detail: f.detail,
      witness: f.witness ?? null,
      clauses: f.clauses ?? null,
    })
  );
const isWitViol = (f: W.DeclFinding) =>
  f.kind !== "REFACTOR_ONLY" ||
  ["weaker", "removed", "incomparable", "unknown"].includes(f.direction);
const mkAnn = (f: Finding, status: Ann["status"], e?: Entry): Ann => ({
  ...f,
  status,
  code: T.toUpperCase(T.replaceAll("-", "_")(status)),
  ...(e === undefined ? {} : { owner: e.owner, reason: e.reason }),
  ...(status === "changed-witness" && e !== undefined
    ? { expectedWitnessHash: e.witnessHash }
    : {}),
});
const matchKnown = (
  manifest: C.KnownViolationsManifest,
  kind: "seamId" | "theorem",
  findings: ReadonlyArray<Finding>
) => {
  const keyOf = (e: Entry) => (kind === "seamId" ? e.seamId : e.theorem);
  const ents = A.filter(manifest.entries, (e) => keyOf(e) !== undefined);
  const used = new Set<number>();
  const anns: Array<Ann> = [];
  let ok = true;
  for (const f of findings) {
    let exact = -1;
    let changed = -1;
    for (let i = 0; i < ents.length; i += 1) {
      const e = ents[i];
      if (e === undefined || used.has(i) || keyOf(e) !== f.key) continue;
      if (e.witnessHash === f.witnessHash) {
        exact = i;
        break;
      }
      if (changed < 0) changed = i;
    }
    const idx = exact >= 0 ? exact : changed;
    const entry = ents[idx];
    if (idx >= 0 && entry !== undefined) {
      used.add(idx);
      if (exact < 0) ok = false;
      anns.push(
        mkAnn(f, exact >= 0 ? "known-violation" : "changed-witness", entry)
      );
    } else {
      ok = false;
      anns.push(mkAnn(f, "new-violation"));
    }
  }
  for (const [i, e] of ents.entries()) {
    const key = keyOf(e);
    if (used.has(i) || key === undefined) continue;
    ok = false;
    anns.push(
      mkAnn({ key, witnessHash: e.witnessHash }, "stale-known-violation", e)
    );
  }
  return { ok, annotations: anns };
};
const appendAnns = (out: string, anns: ReadonlyArray<Ann>) =>
  anns.length === 0
    ? out
    : `${out}\n\nKnown violation annotations:\n${A.join(
        A.map(anns, (a) => `- ${a.key}: ${a.status} (${a.code})`),
        "\n"
      )}`;

export const applyWitnessKnownViolations = (i: {
  readonly result: WitnessRes;
  readonly file?: string | undefined;
  readonly json: boolean;
  readonly baseDir?: string | undefined;
}): Res<WitnessRes> => {
  const { result, file, json, baseDir } = i;
  const rep = result.report;
  if (rep === undefined) return R.succeed(result);
  const view = json ? parseRec(result.output) : undefined;
  const raw =
    view !== undefined && A.isArray(view.findings) ? view.findings : undefined;
  const base =
    raw === undefined
      ? undefined
      : A.map(raw, (item, idx) => {
          const f = rep.findings[idx];
          return isRec(item) && f !== undefined
            ? { ...item, witnessHash: witHash(f) }
            : item;
        });
  const findings: Array<Finding & { readonly rawIndex: number }> = [];
  for (const [rawIndex, f] of rep.findings.entries())
    if (isWitViol(f))
      findings.push({ key: f.name, witnessHash: witHash(f), rawIndex });
  if (file === undefined)
    return R.succeed(
      view === undefined || base === undefined
        ? result
        : { ...result, output: encJson({ ...view, findings: base }) }
    );
  const loaded = loadKnownViolations({ file, baseDir });
  if (R.isFailure(loaded)) return R.fail<Err>(loaded.failure);
  const entries = A.filter(
    loaded.success.entries,
    (e) => e.theorem !== undefined
  );
  const m = matchKnown({ ...loaded.success, entries }, "theorem", findings);
  let output = appendAnns(result.output, m.annotations);
  if (json && view !== undefined && base !== undefined) {
    const byIdx = new Map(
      A.map(findings, (f, idx) => [f.rawIndex, m.annotations[idx]] as const)
    );
    const mapped = A.map(base, (item, idx) => {
      const a = byIdx.get(idx);
      return isRec(item) && a !== undefined
        ? {
            ...item,
            annotation: a.status,
            ...(a.status === "known-violation" ? { knownViolation: true } : {}),
          }
        : item;
    });
    output = encJson({
      ...view,
      findings: mapped,
      knownViolations: m.annotations,
    });
  }
  return R.succeed({ ...result, output, exitCode: m.ok ? 0 : 2 });
};
export const applyStatefulDriftKnownViolations = (i: {
  readonly rawInput: unknown;
  readonly verdict: C.GateVerdict;
  readonly manifest: C.KnownViolationsManifest;
}) => {
  const { rawInput, verdict, manifest } = i;
  if (verdict.verdict === "INFRA_ERROR" || verdict.verdict === "VACUOUS_CHECK")
    return undefined;
  const rawSeam =
    isRec(rawInput) && typeof rawInput.seamId === "string"
      ? rawInput.seamId
      : undefined;
  let findings: Array<Finding> = [];
  if (verdict.verdict === "IMPL_VIOLATION")
    findings = [
      {
        key: verdict.counterexample.seamId,
        witnessHash: verdict.counterexample.witnessDigest,
      },
    ];
  else if (verdict.verdict === "BOUNDARY_CHANGE")
    findings = A.map(verdict.witnesses, (w) => ({
      key: w.seamId,
      witnessHash: w.witnessDigest,
    }));
  const scopes = new Set<string>([
    ...(rawSeam === undefined ? [] : [rawSeam]),
    ...A.map(findings, (f) => f.key),
  ]);
  const entries = A.filter(
    manifest.entries,
    (e) => e.seamId !== undefined && (scopes.size === 0 || scopes.has(e.seamId))
  );
  return matchKnown({ ...manifest, entries }, "seamId", findings);
};
export const applyTraceDiffKnownViolations = (i: {
  readonly result: TraceRes;
  readonly file: string;
  readonly args: ReadonlyArray<string>;
}): Res<Out> => {
  const { result, file, args } = i;
  const rec = result.traceDiff;
  if (rec === undefined || rec.verdict === "VACUOUS_CHECK")
    return R.succeed(result);
  let cwd: string | undefined;
  for (let idx = 0; idx < args.length; idx += 1) {
    const a = args[idx] ?? "";
    if (a === "--cwd") cwd = args[idx + 1];
    else if (T.startsWith("--cwd=")(a)) cwd = T.slice(6)(a);
  }
  const loaded = loadKnownViolations({ file, baseDir: cwd });
  if (R.isFailure(loaded)) return R.fail<Err>(loaded.failure);
  const findings =
    rec.verdict === "equivalent"
      ? []
      : [{ key: rec.seamId, witnessHash: rec.receiptDigest }];
  const entries = A.filter(
    loaded.success.entries,
    (e) => e.seamId === rec.seamId
  );
  const m = matchKnown({ ...loaded.success, entries }, "seamId", findings);
  const active = A.some(m.annotations, (a) => a.status === "known-violation");
  let output = appendAnns(result.output, m.annotations);
  if (A.contains(args, "--json")) {
    const parsed = C.decodeTraceJson(result.output);
    output =
      R.isSuccess(parsed) && isRec(parsed.success)
        ? C.encodeTraceJson({
            ...parsed.success,
            ...(active ? { knownViolation: "known-violation" } : {}),
            knownViolations: m.annotations,
          })
        : result.output;
  }
  return R.succeed({ output, exitCode: m.ok ? 0 : 2 });
};
