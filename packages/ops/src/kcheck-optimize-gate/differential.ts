import { createHash } from "node:crypto";
import { readFileSync, statSync } from "node:fs";
import { resolve } from "node:path";
import { isDeepStrictEqual } from "node:util";

import * as Arr from "effect/Array";
import * as Str from "effect/String";

import * as Arena from "./arena.ts";

const OK_RE =
  /^ok format=(\S+) lean=(\S+) names=(\d+) levels=(\d+) exprs=(\d+) decls=(\d+) axioms=(\d+) defs=(\d+) thms=(\d+) opaques=(\d+) quots=(\d+) inductives=(\d+) ctors=(\d+) recs=(\d+)$/u;

const POLICY_REJECT_RE = /^error: line \d+: disallowed axiom: (\S+)\n$/u;

export interface ParsedSummary {
  readonly format: string;
  readonly lean: string;
  readonly names: number;
  readonly levels: number;
  readonly exprs: number;
  readonly decls: number;
  readonly axioms: number;
  readonly defs: number;
  readonly thms: number;
  readonly opaques: number;
  readonly quots: number;
  readonly inductives: number;
  readonly ctors: number;
  readonly recs: number;
}

type DifferentialVerdict = "accept" | "reject" | "decline";

type MismatchReason =
  | "candidate-error"
  | "reference-error"
  | "reference-failure"
  | "candidate-decline"
  | "verdict-mismatch"
  | "exit-mismatch"
  | "policy-mismatch"
  | "invalid-summary"
  | "axiom-mismatch"
  | "summary-mismatch";

export interface DifferentialCaseInput {
  readonly id: string;
  readonly scope: "offline" | "arena";
  readonly name?: string | undefined;
  readonly allowPolicyExit?: boolean | undefined;
  readonly candidate: Arena.Run;
  readonly reference: Arena.Run;
}

export interface DifferentialCase {
  readonly id: string;
  readonly scope: "offline" | "arena";
  readonly ok: boolean;
  readonly candidateVerdict: DifferentialVerdict;
  readonly referenceVerdict: DifferentialVerdict;
  readonly candidateExit: number;
  readonly referenceExit: number;
  readonly candidateSummary: ParsedSummary | null;
  readonly referenceSummary: ParsedSummary | null;
  readonly reason: MismatchReason | null;
  readonly detail: string | null;
}

const parseCount = (raw: string | undefined): number | undefined => {
  if (raw === undefined || !/^\d+$/u.test(raw)) return undefined;
  const n = Number.parseInt(raw, 10);
  return Number.isSafeInteger(n) && n >= 0 ? n : undefined;
};

export const parseSummary = (stdout: string): ParsedSummary | undefined => {
  const hit = OK_RE.exec(Str.trim(stdout));
  if (hit === null) return undefined;
  const format = hit[1];
  const lean = hit[2];
  const names = parseCount(hit[3]);
  const levels = parseCount(hit[4]);
  const exprs = parseCount(hit[5]);
  const decls = parseCount(hit[6]);
  const axioms = parseCount(hit[7]);
  const defs = parseCount(hit[8]);
  const thms = parseCount(hit[9]);
  const opaques = parseCount(hit[10]);
  const quots = parseCount(hit[11]);
  const inductives = parseCount(hit[12]);
  const ctors = parseCount(hit[13]);
  const recs = parseCount(hit[14]);
  if (
    format === undefined ||
    lean === undefined ||
    names === undefined ||
    levels === undefined ||
    exprs === undefined ||
    decls === undefined ||
    axioms === undefined ||
    defs === undefined ||
    thms === undefined ||
    opaques === undefined ||
    quots === undefined ||
    inductives === undefined ||
    ctors === undefined ||
    recs === undefined
  )
    return undefined;
  return {
    format,
    lean,
    names,
    levels,
    exprs,
    decls,
    axioms,
    defs,
    thms,
    opaques,
    quots,
    inductives,
    ctors,
    recs,
  };
};

const policyAxiom = (r: Arena.Run): string | undefined => {
  if (r.error !== undefined || r.signal !== null) return undefined;
  if (r.status !== 3 || r.stdout !== "") return undefined;
  return POLICY_REJECT_RE.exec(r.stderr)?.[1];
};

const runDetail = (r: Arena.Run): string =>
  Str.slice(
    0,
    200
  )(Str.trim(r.error?.message ?? r.signal ?? `${r.stdout}${r.stderr}`));

const classify = (
  r: Arena.Run,
  name: string | undefined
): DifferentialVerdict => {
  const verdict = Arena.classify(name === undefined ? r : { ...r, name });
  if (verdict === "accept" || verdict === "reject") return verdict;
  return "decline";
};

export const compareDifferential = (
  input: DifferentialCaseInput
): DifferentialCase => {
  const { id, scope, name, allowPolicyExit, candidate, reference } = input;
  const candidateVerdict = classify(candidate, name);
  const referenceVerdict = classify(reference, name);
  const candidateExit = candidate.status ?? -1;
  const referenceExit = reference.status ?? -1;
  const candidateSummary =
    candidateVerdict === "accept"
      ? (parseSummary(candidate.stdout) ?? null)
      : null;
  const referenceSummary =
    referenceVerdict === "accept"
      ? (parseSummary(reference.stdout) ?? null)
      : null;
  const base = {
    id,
    scope,
    candidateVerdict,
    referenceVerdict,
    candidateExit,
    referenceExit,
    candidateSummary,
    referenceSummary,
  };
  const fail = (reason: MismatchReason, detail: string): DifferentialCase => ({
    ...base,
    ok: false,
    reason,
    detail,
  });
  const pass = (): DifferentialCase => ({
    ...base,
    ok: true,
    reason: null,
    detail: null,
  });
  if (reference.error !== undefined || reference.signal !== null)
    return fail("reference-error", runDetail(reference));
  if (candidate.error !== undefined || candidate.signal !== null)
    return fail("candidate-error", runDetail(candidate));
  const refPolicy = policyAxiom(reference);
  const refPolicyOk = allowPolicyExit === true && refPolicy !== undefined;
  if (referenceExit !== 0 && referenceExit !== 1 && referenceExit !== 3)
    return fail(
      "reference-failure",
      `unexpected reference exit ${String(referenceExit)}`
    );
  if (referenceVerdict === "decline" && !refPolicyOk)
    return fail("reference-failure", runDetail(reference));
  if (candidateVerdict !== referenceVerdict)
    return fail(
      "verdict-mismatch",
      `candidate=${candidateVerdict} reference=${referenceVerdict}`
    );
  if (candidateExit !== referenceExit)
    return fail(
      "exit-mismatch",
      `candidate=${String(candidateExit)} reference=${String(referenceExit)}`
    );
  if (referenceExit === 3) {
    if (allowPolicyExit !== true || refPolicy === undefined)
      return fail("reference-failure", runDetail(reference));
    const candPolicy = policyAxiom(candidate);
    if (candPolicy === undefined || candPolicy !== refPolicy)
      return fail(
        "policy-mismatch",
        `candidate=${candPolicy ?? "invalid"} reference=${refPolicy}`
      );
    return pass();
  }
  if (candidateVerdict === "decline")
    return fail("candidate-decline", runDetail(candidate));
  if (candidateVerdict === "accept") {
    if (candidateSummary === null || referenceSummary === null)
      return fail("invalid-summary", "unparsable ok summary");
    if (candidateSummary.axioms !== referenceSummary.axioms)
      return fail(
        "axiom-mismatch",
        `candidate=${String(candidateSummary.axioms)} reference=${String(referenceSummary.axioms)}`
      );
    if (!isDeepStrictEqual(candidateSummary, referenceSummary))
      return fail("summary-mismatch", "checker summary mismatch");
  }
  return pass();
};

export const summarizeDifferential = (input: {
  readonly referenceBin: string;
  readonly referenceSha256: string | null;
  readonly cases: ReadonlyArray<DifferentialCase>;
  readonly error?: string | undefined;
}) => {
  const mismatches = Arr.filter(input.cases, (c) => !c.ok);
  const matched = input.cases.length - mismatches.length;
  return {
    ok:
      input.error === undefined &&
      input.cases.length > 0 &&
      mismatches.length === 0,
    reference: { path: input.referenceBin, sha256: input.referenceSha256 },
    total: input.cases.length,
    matched,
    mismatched: mismatches.length,
    mismatches,
    cases: input.cases,
    ...(input.error === undefined ? {} : { error: input.error }),
  };
};

export interface ResolvedBinary {
  readonly path: string;
  readonly exists: boolean;
  readonly sha256: string | null;
}

export const resolveBinary = (input: {
  readonly rawPath: string;
  readonly cwd?: string | undefined;
}): ResolvedBinary => {
  const absPath =
    input.cwd === undefined
      ? resolve(input.rawPath)
      : resolve(input.cwd, input.rawPath);
  if (
    input.rawPath.length === 0 ||
    statSync(absPath, { throwIfNoEntry: false })?.isFile() !== true
  )
    return { path: absPath, exists: false, sha256: null };
  const digest = createHash("sha256")
    .update(readFileSync(absPath))
    .digest("hex");
  return { path: absPath, exists: true, sha256: digest };
};
