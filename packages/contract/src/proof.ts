import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { AssuranceManifest } from "./assurance.ts";
import { digestOf, strictlySorted } from "./internal.ts";
import { Sha256Digest } from "./merkle.ts";
import { WellFormedString as NE, WellFormedText } from "./text.ts";
const St = S.Struct;
const PositiveInt = S.Int.check(S.isGreaterThanOrEqualTo(1));
export const RerunOutcome = S.Literals(["pass", "fail", "inconclusive"]);
export type RerunOutcome = typeof RerunOutcome.Type;
export const RerunAttempt = St({
  targetId: NE,
  subjectDigest: Sha256Digest,
  ordinal: PositiveInt,
  outcome: RerunOutcome,
  evidenceDigest: Sha256Digest,
});
export type RerunAttempt = typeof RerunAttempt.Type;
export type RerunInput = Omit<RerunAttempt, "ordinal">;
const rerunDigest = (maxAttempts: number, es: ReadonlyArray<RerunAttempt>) =>
  digestOf("rerun-ledger/1", [
    maxAttempts,
    Arr.map(es, (e) => [
      e.targetId,
      e.subjectDigest,
      e.ordinal,
      e.outcome,
      e.evidenceDigest,
    ]),
  ]);
type RerunState = [subjectDigest: string, sealed: boolean, n: number];
const rerunProblem = (maxAttempts: number, es: ReadonlyArray<RerunAttempt>) => {
  const states = new Map<string, RerunState>();
  for (const e of es) {
    const s =
      states.get(e.targetId) ?? ([e.subjectDigest, false, 0] as RerunState);
    if (s[1]) return "rerun after pass";
    if (s[0] !== e.subjectDigest) return "subject mutation";
    if (e.ordinal !== s[2] + 1) return "non-contiguous rerun ordinal";
    if (e.ordinal > maxAttempts) return "rerun budget exceeded";
    s[1] = e.outcome === "pass";
    s[2] = e.ordinal;
    states.set(e.targetId, s);
  }
  return true;
};
export const RerunLedger = St({
  schemaVersion: S.Literal("rerun-ledger/1"),
  maxAttempts: PositiveInt,
  entries: S.Array(RerunAttempt),
  ledgerDigest: Sha256Digest,
}).check(
  S.makeFilter((l) => {
    const ok = rerunProblem(l.maxAttempts, l.entries);
    if (ok !== true) return ok;
    return l.ledgerDigest === rerunDigest(l.maxAttempts, l.entries) || "digest";
  })
);
export type RerunLedger = typeof RerunLedger.Type;
export const makeRerunLedger = (input: {
  readonly maxAttempts: number;
  readonly entries?: ReadonlyArray<RerunAttempt>;
}) => {
  const entries = input.entries ?? [];
  return S.decodeResult(RerunLedger)({
    schemaVersion: "rerun-ledger/1",
    maxAttempts: input.maxAttempts,
    entries,
    ledgerDigest: rerunDigest(input.maxAttempts, entries),
  });
};
export const RerunTargetRequirement = St({
  targetId: NE,
  subjectDigest: Sha256Digest,
});
export type RerunTargetRequirement = typeof RerunTargetRequirement.Type;
const targetPlanDigest = (ts: ReadonlyArray<RerunTargetRequirement>) =>
  digestOf(
    "rerun-target-plan/1",
    Arr.map(ts, (t) => [t.targetId, t.subjectDigest])
  );
export const RerunTargetPlan = St({
  schemaVersion: S.Literal("rerun-target-plan/1"),
  targets: S.NonEmptyArray(RerunTargetRequirement),
  planDigest: Sha256Digest,
}).check(
  S.makeFilter((p) =>
    !strictlySorted(
      Arr.map(p.targets, (t) => t.targetId),
      Order.String
    )
      ? "non-canonical rerun target plan"
      : p.planDigest === targetPlanDigest(p.targets) ||
        "rerun target plan digest"
  )
);
export type RerunTargetPlan = typeof RerunTargetPlan.Type;
export const makeRerunTargetPlan = (
  targets: ReadonlyArray<RerunTargetRequirement>
) => {
  const sorted = Arr.sort(
    targets,
    Order.mapInput(Order.String, (t: RerunTargetRequirement) => t.targetId)
  );
  return S.decodeUnknownResult(RerunTargetPlan)({
    schemaVersion: "rerun-target-plan/1",
    targets: sorted,
    planDigest: targetPlanDigest(sorted),
  });
};
export const recordRerun = (input: {
  readonly ledger: RerunLedger;
  readonly attempt: RerunInput;
}) => {
  const prior = Arr.filter(
    input.ledger.entries,
    (e) => e.targetId === input.attempt.targetId
  ).length;
  return makeRerunLedger({
    maxAttempts: input.ledger.maxAttempts,
    entries: [
      ...input.ledger.entries,
      { ...input.attempt, ordinal: prior + 1 },
    ],
  });
};
export const WatchedSpan = St({
  path: NE,
  startLine: PositiveInt,
  endLine: PositiveInt,
  digest: Sha256Digest,
}).check(
  S.makeFilter((s) => s.endLine >= s.startLine || "inverted watched span")
);
export type WatchedSpan = typeof WatchedSpan.Type;
export const WatchedSpanObservation = St({
  path: NE,
  startLine: PositiveInt,
  endLine: PositiveInt,
  content: WellFormedText,
}).check(
  S.makeFilter(
    (o) =>
      o.endLine - o.startLine + 1 ===
        Str.split("\n")(o.content).length -
          (Str.endsWith("\n")(o.content) ? 1 : 0) ||
      "span content line mismatch"
  )
);
export type WatchedSpanObservation = typeof WatchedSpanObservation.Type;
export const watchedSpanDigest = (content: string): Sha256Digest =>
  digestOf("watched-span/1", [content]);
export const pinWatchedSpan = (o: WatchedSpanObservation) =>
  Result.flatMap(S.decodeResult(WatchedSpanObservation)(o), (valid) =>
    S.decodeResult(WatchedSpan)({
      ...valid,
      digest: watchedSpanDigest(valid.content),
    })
  );
const spanOrder: Order.Order<
  Pick<WatchedSpan, "path" | "startLine" | "endLine">
> = Order.mapInput(
  Order.Tuple([Order.String, Order.Number, Order.Number]),
  (s) => [s.path, s.startLine, s.endLine] as const
);
const spansDigest = (spans: ReadonlyArray<WatchedSpan>) =>
  digestOf("watched-spans/1", [
    Arr.map(spans, (s) => [s.path, s.startLine, s.endLine, s.digest]),
  ]);
export const WatchedSpanSet = St({
  schemaVersion: S.Literal("watched-spans/1"),
  spans: S.NonEmptyArray(WatchedSpan),
  spansDigest: Sha256Digest,
}).check(
  S.makeFilter((s) =>
    !strictlySorted(s.spans, spanOrder)
      ? "non-canonical watched spans"
      : s.spansDigest === spansDigest(s.spans) || "watched spans digest"
  )
);
export type WatchedSpanSet = typeof WatchedSpanSet.Type;
export const makeWatchedSpanSet = (input: ReadonlyArray<WatchedSpan>) => {
  const spans = Arr.sort(input, spanOrder);
  return S.decodeUnknownResult(WatchedSpanSet)({
    schemaVersion: "watched-spans/1",
    spans,
    spansDigest: spansDigest(spans),
  });
};
export const checkWatchedSpans = (input: {
  readonly expected: WatchedSpanSet;
  readonly observations: ReadonlyArray<WatchedSpanObservation>;
}): Result.Result<WatchedSpanSet, "no-rot-violation" | S.SchemaError> => {
  const expected = S.decodeResult(WatchedSpanSet)(input.expected);
  if (Result.isFailure(expected)) return Result.fail(expected.failure);
  const decoded = S.decodeResult(S.Array(WatchedSpanObservation))(
    input.observations
  );
  if (Result.isFailure(decoded)) return Result.fail(decoded.failure);
  const matches = (span: WatchedSpan) =>
    Arr.filter(decoded.success, (o) => spanOrder(o, span) === 0);
  const intact = Arr.every(expected.success.spans, (span) => {
    const found = matches(span);
    return (
      found.length === 1 &&
      watchedSpanDigest(found[0]?.content ?? "") === span.digest
    );
  });
  return decoded.success.length === expected.success.spans.length && intact
    ? Result.succeed(expected.success)
    : Result.fail("no-rot-violation");
};
export const ProofBlock = St({
  schemaVersion: S.Literal("proof-block/1"),
  moduleName: NE,
  manifestDigest: Sha256Digest,
  receiptDigest: Sha256Digest,
  intentDigest: Sha256Digest,
  rerunDigest: Sha256Digest,
  watchedDigest: Sha256Digest,
  blockDigest: Sha256Digest,
}).check(
  S.makeFilter((b) => b.blockDigest === proofBlockDigest(b) || "proof digest")
);
export type ProofBlock = typeof ProofBlock.Type;
export type ProofBlockInput = Omit<ProofBlock, "schemaVersion" | "blockDigest">;
const proofBlockDigest = (b: Omit<ProofBlock, "blockDigest">) =>
  digestOf("proof-block/1", [
    b.schemaVersion,
    b.moduleName,
    b.manifestDigest,
    b.receiptDigest,
    b.intentDigest,
    b.rerunDigest,
    b.watchedDigest,
  ]);
export const makeProofBlock = (input: ProofBlockInput) => {
  const body = { ...input, schemaVersion: "proof-block/1" as const };
  return S.decodeResult(ProofBlock)({
    ...body,
    blockDigest: proofBlockDigest(body),
  });
};
export const proofBlockFor = (input: {
  readonly manifest: AssuranceManifest;
  readonly rerunLedger: RerunLedger;
  readonly targetPlan: RerunTargetPlan;
  readonly watchedSpans: WatchedSpanSet;
  readonly observations: ReadonlyArray<WatchedSpanObservation>;
}): Result.Result<
  ProofBlock,
  | "manifest-not-verified"
  | "unmet-rerun-plan"
  | "no-rot-violation"
  | S.SchemaError
> => {
  const manifest = S.decodeResult(AssuranceManifest)(input.manifest);
  if (Result.isFailure(manifest)) return Result.fail(manifest.failure);
  if (manifest.success.status !== "verified")
    return Result.fail("manifest-not-verified");
  const plan = S.decodeResult(RerunTargetPlan)(input.targetPlan);
  if (Result.isFailure(plan)) return Result.fail(plan.failure);
  const ledger = S.decodeResult(RerunLedger)(input.rerunLedger);
  if (Result.isFailure(ledger)) return Result.fail(ledger.failure);
  const spans = checkWatchedSpans({
    expected: input.watchedSpans,
    observations: input.observations,
  });
  if (Result.isFailure(spans)) return Result.fail(spans.failure);
  const ledgerTargets = Arr.dedupe(
    Arr.map(ledger.success.entries, (e) => e.targetId)
  );
  const exact =
    ledgerTargets.length === plan.success.targets.length &&
    Arr.every(plan.success.targets, (t) =>
      Arr.contains(ledgerTargets, t.targetId)
    );
  const met =
    exact &&
    Arr.every(plan.success.targets, (req) => {
      const rows = Arr.filter(
        ledger.success.entries,
        (e) => e.targetId === req.targetId
      );
      const fin = rows[rows.length - 1];
      return (
        fin !== undefined &&
        fin.outcome === "pass" &&
        fin.subjectDigest === req.subjectDigest
      );
    });
  return met
    ? makeProofBlock({
        moduleName: manifest.success.moduleName,
        manifestDigest: manifest.success.manifestDigest,
        receiptDigest: manifest.success.receiptDigest,
        intentDigest: manifest.success.intent.ledgerDigest,
        rerunDigest: ledger.success.ledgerDigest,
        watchedDigest: spans.success.spansDigest,
      })
    : Result.fail("unmet-rerun-plan");
};
const proofJson = S.fromJsonString(ProofBlock);
export const formatProofBlock = (block: ProofBlock) =>
  `\`\`\`proofseam-proof\n${S.encodeSync(proofJson)(block)}\n\`\`\``;
export const verifyProofBlock = (
  text: string
): Result.Result<ProofBlock, "malformed-proof-block" | S.SchemaError> => {
  const match = /^```proofseam-proof\n([^\n]+)\n```\n?$/u.exec(text);
  return match?.[1] === undefined
    ? Result.fail("malformed-proof-block")
    : S.decodeResult(proofJson)(match[1]);
};
