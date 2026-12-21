import * as fs from "node:fs";
import * as path from "node:path";

import * as C from "@proofseam/core/contract";
import type * as W from "@proofseam/core/witness";
import * as A from "effect/Array";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { isRec } from "./cli-shared.ts";

const parseJson = S.decodeUnknownResult(S.fromJsonString(S.Unknown));
const encodeJson = S.encodeUnknownSync(S.fromJsonString(S.Unknown));
type Err = { readonly code: "io" | "schema"; readonly message: string };
type Finding = { readonly key: string; readonly witnessHash: C.Sha256Digest };
type Entry = C.KnownViolationEntry;
type Ann = C.KnownViolationAnnotation;
type Status = Ann["status"];
type R<A> = Result.Result<A, Err>;
type Out = { readonly output: string; readonly exitCode: number };
type WitnessResult = Out & { readonly report?: W.WitnessReport | undefined };
type TraceResult = Out & {
  readonly traceDiff?: C.TraceDiffReceipt | undefined;
};

const parseRecord = (text: string) => {
  const p = parseJson(text);
  return Result.isSuccess(p) && isRec(p.success) ? p.success : undefined;
};

export const extractKnownViolationsFlag = (
  av: ReadonlyArray<string>
): Result.Result<
  { readonly args: ReadonlyArray<string>; readonly file?: string },
  string
> => {
  for (let i = 0; i < av.length; i += 1) {
    const a = av[i] ?? "";
    if (a === "--") break;
    const prefix = "--known-violations=";
    if (a !== "--known-violations" && !Str.startsWith(prefix)(a)) continue;
    const file =
      a === "--known-violations" ? av[i + 1] : Str.slice(prefix.length)(a);
    if (
      file === undefined ||
      file === "" ||
      (a === "--known-violations" && Str.startsWith("--")(file))
    )
      return Result.fail("Missing value: --known-violations");
    return Result.succeed({
      args:
        a === "--known-violations"
          ? [...av.slice(0, i), ...av.slice(i + 2)]
          : [...av.slice(0, i), ...av.slice(i + 1)],
      file,
    });
  }
  return Result.succeed({ args: av });
};

export const loadKnownViolations = (input: {
  readonly file: string;
  readonly baseDir?: string | undefined;
}): R<C.KnownViolationsManifest> => {
  const raw = Result.try({
    try: () =>
      fs.readFileSync(path.resolve(input.baseDir ?? ".", input.file), "utf8"),
    catch: () => undefined,
  });
  if (Result.isFailure(raw))
    return Result.fail({
      code: "io",
      message: `Known violations unreadable: ${input.file}`,
    });
  const decoded = C.decodeKnownViolationsJson(raw.success);
  if (Result.isFailure(decoded))
    return Result.fail({
      code: "schema",
      message: `Invalid known violations ${input.file}: ${decoded.failure.message}`,
    });
  return Result.succeed(decoded.success);
};

const witnessFindingHash = (f: W.DeclFinding): C.Sha256Digest =>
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

const isWitnessViolation = (f: W.DeclFinding): boolean =>
  f.kind !== "REFACTOR_ONLY" ||
  f.direction === "weaker" ||
  f.direction === "removed" ||
  f.direction === "incomparable" ||
  f.direction === "unknown";

const annotation = (finding: Finding, status: Status, entry?: Entry): Ann => ({
  ...finding,
  status,
  code: Str.toUpperCase(Str.replaceAll("-", "_")(status)),
  ...(entry === undefined ? {} : { owner: entry.owner, reason: entry.reason }),
  ...(status === "changed-witness" && entry !== undefined
    ? { expectedWitnessHash: entry.witnessHash }
    : {}),
});

const matchKnownViolations = (input: {
  readonly manifest: C.KnownViolationsManifest;
  readonly keyKind: "seamId" | "theorem";
  readonly findings: ReadonlyArray<Finding>;
}): { readonly ok: boolean; readonly annotations: ReadonlyArray<Ann> } => {
  const { manifest, keyKind, findings } = input;
  const keyOf = (e: Entry) => (keyKind === "seamId" ? e.seamId : e.theorem);
  const entries = A.filter(manifest.entries, (e) => keyOf(e) !== undefined);
  const used = new Set<number>();
  const annotations: Array<Ann> = [];
  let ok = true;
  for (const finding of findings) {
    let exact = -1;
    let changed = -1;
    for (let i = 0; i < entries.length; i += 1) {
      const e = entries[i];
      if (e === undefined || used.has(i) || keyOf(e) !== finding.key) continue;
      if (e.witnessHash === finding.witnessHash) {
        exact = i;
        break;
      }
      if (changed < 0) changed = i;
    }
    const index = exact >= 0 ? exact : changed;
    const entry = entries[index];
    if (index >= 0 && entry !== undefined) {
      used.add(index);
      const active = exact >= 0;
      if (!active) ok = false;
      annotations.push(
        annotation(
          finding,
          active ? "known-violation" : "changed-witness",
          entry
        )
      );
      continue;
    }
    ok = false;
    annotations.push(annotation(finding, "new-violation"));
  }
  for (const [index, entry] of entries.entries()) {
    if (used.has(index)) continue;
    const key = keyOf(entry);
    if (key === undefined) continue;
    ok = false;
    annotations.push(
      annotation(
        { key, witnessHash: entry.witnessHash },
        "stale-known-violation",
        entry
      )
    );
  }
  return { ok, annotations };
};

const annotationLines = (annotations: ReadonlyArray<Ann>) =>
  A.join(
    A.map(annotations, (a) => `- ${a.key}: ${a.status} (${a.code})`),
    "\n"
  );

const annotateFinding = (raw: Record<string, unknown>, a: Ann) => ({
  ...raw,
  annotation: a.status,
  ...(a.status === "known-violation" ? { knownViolation: true } : {}),
});

export const applyWitnessKnownViolations = (input: {
  readonly result: WitnessResult;
  readonly file?: string | undefined;
  readonly json: boolean;
  readonly baseDir?: string | undefined;
}): R<WitnessResult> => {
  const { result, file, json } = input;
  const report = result.report;
  if (report === undefined) return Result.succeed(result);
  let view = json ? parseRecord(result.output) : undefined;
  const raw =
    view !== undefined && A.isArray(view.findings) ? view.findings : undefined;
  const hashed =
    raw === undefined
      ? undefined
      : A.map(raw, (item, index) => {
          const f = report.findings[index];
          return isRec(item) && f !== undefined
            ? { ...item, witnessHash: witnessFindingHash(f) }
            : item;
        });
  const base = hashed ?? raw;
  const findings: Array<Finding & { readonly rawIndex: number }> = [];
  for (const [rawIndex, f] of report.findings.entries())
    if (isWitnessViolation(f))
      findings.push({
        key: f.name,
        witnessHash: witnessFindingHash(f),
        rawIndex,
      });
  if (file === undefined)
    return Result.succeed(
      view === undefined || base === undefined
        ? result
        : { ...result, output: encodeJson({ ...view, findings: base }) }
    );
  const loaded = loadKnownViolations({
    file,
    ...(input.baseDir === undefined ? {} : { baseDir: input.baseDir }),
  });
  if (Result.isFailure(loaded)) return Result.fail<Err>(loaded.failure);
  const entries = A.filter(
    loaded.success.entries,
    (e) => e.theorem !== undefined
  );
  const match = matchKnownViolations({
    manifest: { ...loaded.success, entries },
    keyKind: "theorem",
    findings,
  });
  let output = result.output;
  if (json && view !== undefined && base !== undefined) {
    const byIndex = new Map(
      A.map(findings, (f, i) => [f.rawIndex, match.annotations[i]] as const)
    );
    const mapped = A.map(base, (item, index) => {
      const a = byIndex.get(index);
      return isRec(item) && a !== undefined ? annotateFinding(item, a) : item;
    });
    output = encodeJson({
      ...view,
      findings: mapped,
      knownViolations: match.annotations,
    });
  } else if (match.annotations.length > 0)
    output = `${result.output}\n\nKnown violation annotations:\n${annotationLines(match.annotations)}`;
  return Result.succeed({ ...result, output, exitCode: match.ok ? 0 : 2 });
};

export const applyStatefulDriftKnownViolations = (input: {
  readonly rawInput: unknown;
  readonly verdict: C.GateVerdict;
  readonly manifest: C.KnownViolationsManifest;
}) => {
  const { rawInput, verdict, manifest } = input;
  if (verdict.verdict === "INFRA_ERROR" || verdict.verdict === "VACUOUS_CHECK")
    return undefined;
  const rawSeam =
    isRec(rawInput) && typeof rawInput.seamId === "string"
      ? rawInput.seamId
      : undefined;
  const findings: Array<Finding> = [];
  if (verdict.verdict === "IMPL_VIOLATION")
    findings.push({
      key: verdict.counterexample.seamId,
      witnessHash: verdict.counterexample.witnessDigest,
    });
  else if (verdict.verdict === "BOUNDARY_CHANGE")
    for (const w of verdict.witnesses)
      findings.push({ key: w.seamId, witnessHash: w.witnessDigest });
  const scopes = new Set<string>(rawSeam === undefined ? [] : [rawSeam]);
  for (const f of findings) scopes.add(f.key);
  const entries = A.filter(
    manifest.entries,
    (e) => e.seamId !== undefined && (scopes.size === 0 || scopes.has(e.seamId))
  );
  return matchKnownViolations({
    manifest: { ...manifest, entries },
    keyKind: "seamId",
    findings,
  });
};

export const applyTraceDiffKnownViolations = (input: {
  readonly result: TraceResult;
  readonly file: string;
  readonly args: ReadonlyArray<string>;
}): R<Out> => {
  const { result, file, args } = input;
  const receipt = result.traceDiff;
  if (receipt === undefined || receipt.verdict === "VACUOUS_CHECK")
    return Result.succeed(result);
  let cwd: string | undefined;
  for (let i = 0; i < args.length; i += 1) {
    const a = args[i] ?? "";
    if (a === "--cwd") cwd = args[i + 1];
    else if (Str.startsWith("--cwd=")(a)) cwd = Str.slice(6)(a);
  }
  const loaded = loadKnownViolations({
    file,
    ...(cwd === undefined ? {} : { baseDir: cwd }),
  });
  if (Result.isFailure(loaded)) return Result.fail<Err>(loaded.failure);
  const findings =
    receipt.verdict === "equivalent"
      ? []
      : [{ key: receipt.seamId, witnessHash: receipt.receiptDigest }];
  const entries = A.filter(
    loaded.success.entries,
    (e) => e.seamId === receipt.seamId
  );
  const match = matchKnownViolations({
    manifest: { ...loaded.success, entries },
    keyKind: "seamId",
    findings,
  });
  const active = A.some(
    match.annotations,
    (a) => a.status === "known-violation"
  );
  let output = result.output;
  if (A.contains(args, "--json")) {
    const parsed = C.decodeTraceJson(result.output);
    if (Result.isSuccess(parsed) && isRec(parsed.success))
      output = C.encodeTraceJson({
        ...parsed.success,
        ...(active ? { knownViolation: "known-violation" } : {}),
        knownViolations: match.annotations,
      });
  } else if (match.annotations.length > 0)
    output = `${result.output}\n\nKnown violation annotations:\n${annotationLines(match.annotations)}`;
  return Result.succeed({ output, exitCode: match.ok ? 0 : 2 });
};
