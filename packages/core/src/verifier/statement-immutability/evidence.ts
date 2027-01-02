import * as Arr from "effect/Array";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import * as C from "../../contract/index.ts";
import { isForbiddenKernelAxiom } from "../verdict-axioms.ts";
import { sortUniqueStrings } from "./verdict.ts";

const H = C.Sha256Digest;

const FORBIDDEN_EVIDENCE_TOKEN_RE =
  /(?:^|[^A-Za-z0-9_'.])(?:sorryAx|sorry|native_decide|admit|Lean\.ofReduceBool|Lean\.ofReduceNat|Lean\.trustCompiler)(?:$|[^A-Za-z0-9_'.])|(?:^|\.)_native(?:\.|$)/u;

const AXIOM_NAME_RE = /^[\p{L}_][\p{L}\p{N}_'!?]*(?:\.[\p{L}\p{N}_'!?]+)*$/u;

export interface ParsedClaimEvidence {
  readonly axioms: ReadonlyArray<string>;
  readonly statementSignature: string | undefined;
  readonly closureDigest: string | undefined;
  readonly nonVacuity: C.VacuityStatus | undefined;
  readonly reused: string | undefined;
}

const REUSED_RE = /^reused-oleans=[1-9]\d*\(sha256:[0-9a-f]{64}\)$/u;
const REUSED_LOC = "reused-loc=unmeasured";
const META_DEPS_RE =
  /^meta-deps=[A-Za-z_][A-Za-z0-9_']*\(sha256:[0-9a-f]{64}\)(?:,[A-Za-z_][A-Za-z0-9_']*\(sha256:[0-9a-f]{64}\))*$/u;

const KNOWN_KV_PREFIXES = [
  "mem=",
  "sandbox=",
  "quorum=",
  "families=",
  "export=",
  "compare=",
  "tcbLoc=",
  "checkerNominalLoc=",
  "prefilter=",
] as const;

export const isPublicExpectedAxiomClaim = (claim: C.SurfaceClaim): boolean => {
  if (claim.status !== "assumed") return false;
  const segments = Arr.map(Str.split(";")(claim.evidence), Str.trim);
  if (segments[0] !== "expected axiom") return false;
  for (let i = 1; i < segments.length; i += 1) {
    const seg = segments[i] ?? "";
    if (
      seg === "" ||
      !Arr.some(KNOWN_KV_PREFIXES, (p) => Str.startsWith(p)(seg))
    )
      return false;
  }
  return !isForbiddenKernelAxiom(claim.name);
};

export const textStatementSignature = (text: string): string =>
  `text:${C.sha256Digest(Str.trim(text))}`;

export const parseClaimEvidence = (
  claim: C.SurfaceClaim
): Result.Result<ParsedClaimEvidence, string> => {
  const raw = claim.evidence;
  if (FORBIDDEN_EVIDENCE_TOKEN_RE.test(raw))
    return Result.fail(
      `Claim ${claim.name} evidence contains forbidden proof gap or axiom token`
    );
  if (Str.startsWith("proofseam:rust-equiv/1:")(raw)) {
    const parsed = C.parseRealizationEvidence(raw);
    if (Result.isFailure(parsed))
      return Result.fail(
        `Claim ${claim.name} has malformed realization evidence binding`
      );
    for (const ax of parsed.success.axioms) {
      if (isForbiddenKernelAxiom(ax))
        return Result.fail(
          `Claim ${claim.name} references forbidden axiom ${ax}`
        );
    }
    return Result.succeed({
      axioms: sortUniqueStrings(parsed.success.axioms),
      statementSignature: `hash:${parsed.success.theoremDigest}`,
      closureDigest: undefined,
      nonVacuity: undefined,
      reused: undefined,
    });
  }
  const segments = Arr.map(Str.split(";")(raw), Str.trim);
  const head = segments[0];
  if (head === "expected axiom") {
    if (claim.status !== "assumed")
      return Result.fail(
        `Claim ${claim.name} uses expected axiom evidence with status ${claim.status}`
      );
    if (isForbiddenKernelAxiom(claim.name))
      return Result.fail(`Claim ${claim.name} declares forbidden axiom`);
    for (let i = 1; i < segments.length; i += 1) {
      const seg = segments[i] ?? "";
      if (seg === "")
        return Result.fail(`Claim ${claim.name} has empty evidence segment`);
      if (Arr.some(KNOWN_KV_PREFIXES, (p) => Str.startsWith(p)(seg))) continue;
      return Result.fail(
        `Claim ${claim.name} has unrecognized evidence segment: ${seg}`
      );
    }
    return Result.succeed({
      axioms: [claim.name],
      statementSignature: `expected-axiom:${claim.name}`,
      closureDigest: undefined,
      nonVacuity: undefined,
      reused: undefined,
    });
  }
  let expectAxioms = false;
  if (head === "lean4 kernel: axiom-free proof") {
    expectAxioms = false;
  } else if (head === "lean4 kernel proof") {
    expectAxioms = true;
  } else {
    return Result.fail(
      `Claim ${claim.name} has unrecognized kernel evidence header`
    );
  }
  let sawAxioms = false;
  const axioms: Array<string> = [];
  let statementSignature: string | undefined;
  let closureDigest: string | undefined;
  let nonVacuity: C.VacuityStatus | undefined;
  let reused: string | undefined;

  for (let i = 1; i < segments.length; i += 1) {
    const seg = segments[i] ?? "";
    if (seg === "")
      return Result.fail(`Claim ${claim.name} has empty evidence segment`);
    if (Str.startsWith("axioms:")(seg)) {
      if (sawAxioms || !expectAxioms)
        return Result.fail(
          `Claim ${claim.name} has duplicate or unexpected axioms segment`
        );
      sawAxioms = true;
      const body = Str.trim(Str.slice("axioms:".length)(seg));
      if (body === "")
        return Result.fail(`Claim ${claim.name} has empty axioms list`);
      for (const item of Str.split(",")(body)) {
        const ax = Str.trim(item);
        if (!AXIOM_NAME_RE.test(ax))
          return Result.fail(
            `Claim ${claim.name} has malformed axiom identifier: ${ax}`
          );
        if (isForbiddenKernelAxiom(ax))
          return Result.fail(
            `Claim ${claim.name} depends on forbidden axiom ${ax}`
          );
        axioms.push(ax);
      }
      continue;
    }
    if (
      Str.startsWith("stmt=")(seg) ||
      Str.startsWith("statementHash=")(seg) ||
      Str.startsWith("signature=")(seg)
    ) {
      const eq = Str.indexOf("=")(seg);
      const val = eq._tag === "Some" ? Str.slice(eq.value + 1)(seg) : "";
      if (!S.is(H)(val))
        return Result.fail(
          `Claim ${claim.name} has invalid statement hash digest`
        );
      const sig = `hash:${val}`;
      if (statementSignature !== undefined && statementSignature !== sig)
        return Result.fail(
          `Claim ${claim.name} has conflicting statement hash entries`
        );
      statementSignature = sig;
      continue;
    }
    if (Str.startsWith("statement=")(seg)) {
      const val = Str.trim(Str.slice("statement=".length)(seg));
      if (val === "")
        return Result.fail(`Claim ${claim.name} has empty statement signature`);
      const sig = textStatementSignature(val);
      if (statementSignature !== undefined && statementSignature !== sig)
        return Result.fail(
          `Claim ${claim.name} has conflicting statement signatures`
        );
      statementSignature = sig;
      continue;
    }
    if (Str.startsWith("closure=")(seg)) {
      const val = Str.slice("closure=".length)(seg);
      if (!S.is(H)(val))
        return Result.fail(
          `Claim ${claim.name} has invalid closure hash digest`
        );
      if (closureDigest !== undefined && closureDigest !== val)
        return Result.fail(
          `Claim ${claim.name} has conflicting closure hash entries`
        );
      closureDigest = val;
      continue;
    }
    if (Str.startsWith("non-vacuity=")(seg)) {
      const val = Str.slice("non-vacuity=".length)(seg);
      if (!S.is(C.VacuityStatus)(val))
        return Result.fail(
          `Claim ${claim.name} has invalid non-vacuity status: ${val}`
        );
      if (nonVacuity !== undefined && nonVacuity !== val)
        return Result.fail(
          `Claim ${claim.name} has conflicting non-vacuity entries`
        );
      nonVacuity = val;
      continue;
    }
    if (REUSED_RE.test(seg)) {
      i += 1;
      if (reused !== undefined || segments[i] !== REUSED_LOC)
        return Result.fail(
          `Claim ${claim.name} has a malformed reused olean record`
        );
      reused = seg;
      const next = segments[i + 1] ?? "";
      if (META_DEPS_RE.test(next)) {
        i += 1;
        reused = `${seg}; ${next}`;
      }
      continue;
    }
    if (
      claim.premises !== undefined &&
      seg === C.premisesEvidence(claim.premises)
    )
      continue;
    if (Arr.some(KNOWN_KV_PREFIXES, (p) => Str.startsWith(p)(seg))) continue;
    return Result.fail(
      `Claim ${claim.name} has unrecognized evidence segment: ${seg}`
    );
  }

  if (expectAxioms && !sawAxioms)
    return Result.fail(
      `Claim ${claim.name} missing axioms list in kernel proof evidence`
    );
  if (nonVacuity === "vacuous")
    return Result.fail(`Claim ${claim.name} evidence reports vacuous theorem`);

  return Result.succeed({
    axioms: sortUniqueStrings(axioms),
    statementSignature,
    closureDigest,
    nonVacuity,
    reused,
  });
};

export const NO_REUSE = "no reused oleans";

export const reuseRecords = (
  receipt: C.VerificationReceipt
): ReadonlyArray<string> => {
  const parsed = Arr.getSuccesses(
    Arr.map(
      Arr.filter(receipt.claims, (claim) => !isPublicExpectedAxiomClaim(claim)),
      parseClaimEvidence
    )
  );
  const reused = sortUniqueStrings([
    ...Arr.map(parsed, (e) => e.reused ?? NO_REUSE),
    ...(receipt.reusedOleans === undefined
      ? []
      : [C.reusedOleansEvidence(receipt.reusedOleans)]),
  ]);
  return reused.length === 0 ? [NO_REUSE] : reused;
};
