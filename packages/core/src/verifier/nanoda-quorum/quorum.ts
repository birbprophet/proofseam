import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as S from "effect/Schema";
import * as Semaphore from "effect/Semaphore";

import * as C from "../../contract/index.ts";
import { LeanExportArtifact, validateLeanExportArtifact } from "./artifact.ts";
import { permitted } from "./axioms.ts";

export const NanodaReport = S.Struct({
  ...C.QuorumCheckerResult.fields,
  digest: C.Sha256Digest,
  axioms: S.Array(C.WellFormedString),
});
type Report = typeof NanodaReport.Type;
const outcomes = {
  proven: "Proven",
  rejected: "Rejected",
  disagreement: "Disagreement",
  inconclusive: "Inconclusive",
} as const;
export const evaluateKernelQuorum = ({
  artifact,
  required,
  reports,
}: {
  artifact: LeanExportArtifact;
  required: ReadonlyArray<C.QuorumKernelSpec>;
  reports: ReadonlyArray<Report>;
}) => {
  if (
    !validateLeanExportArtifact(artifact) ||
    !S.is(S.Array(NanodaReport))(reports) ||
    Arr.some(
      reports,
      (r) =>
        r.digest !== artifact.expectedDigest || !Arr.every(r.axioms, permitted)
    )
  )
    return "Rejected";
  if (!S.is(S.Array(C.QuorumKernelSpec))(required)) return "Inconclusive";
  const ids = Arr.map(required, (k) => k.kernelId);
  if (
    ids.length < 2 ||
    new Set(ids).size !== ids.length ||
    new Set(Arr.map(required, (k) => k.kernelFamily)).size !== ids.length ||
    reports.length !== ids.length ||
    new Set(Arr.map(reports, (r) => r.kernelId)).size !== ids.length
  )
    return "Inconclusive";
  return outcomes[C.evalQuorum(ids, reports)];
};
export const evaluateNanodaQuorum = (
  input: Parameters<typeof evaluateKernelQuorum>[0]
) => evaluateKernelQuorum(input);
export class CheckerUnavailable extends S.TaggedError<
  CheckerUnavailable,
  { readonly brand: unique symbol }
>()("CheckerUnavailable", {}) {}
export interface WasmKernelReplayBackend {
  readonly replay: (
    artifact: LeanExportArtifact
  ) => Effect.Effect<C.QuorumCheckerVerdict, CheckerUnavailable>;
  readonly drop: Effect.Effect<void>;
}
export const makeWasmKernelReplayPool = (
  instantiate: Effect.Effect<WasmKernelReplayBackend, CheckerUnavailable>
) =>
  Effect.gen(function* () {
    const lock = yield* Semaphore.make(1);
    const [get, invalidate] = yield* Effect.cachedInvalidateWithTTL(
      instantiate,
      "Infinity"
    );
    return (artifact: LeanExportArtifact) =>
      lock.withPermits(1)(
        Effect.gen(function* () {
          if (!validateLeanExportArtifact(artifact)) return "reject" as const;
          const kernel = yield* get.pipe(Effect.onError(() => invalidate));
          return yield* kernel
            .replay(artifact)
            .pipe(
              Effect.onError(() => Effect.andThen(invalidate, kernel.drop))
            );
        })
      );
  });
