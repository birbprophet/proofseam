import { assert } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import type { TraceDiffOptions } from "@proofseam/core/realize";
import * as A from "effect/Array";
import * as Result from "effect/Result";

export const REF_ENTRY = "steppers/reference.mjs";
export const PORT_ENTRY = "steppers/port.mjs";
export const REF_DIGEST = C.sha256Digest("reference stepper v1");
export const PORT_DIGEST = C.sha256Digest("port stepper v1");

export const opts = (
  over: Partial<TraceDiffOptions> = {}
): TraceDiffOptions => ({
  seamId: "controller-loop",
  reference: { entrypoint: REF_ENTRY, digest: REF_DIGEST },
  port: { entrypoint: PORT_ENTRY, digest: PORT_DIGEST },
  ...over,
});

export interface Step {
  readonly tick: number;
  readonly actions: ReadonlyArray<{ readonly yaw: number }>;
  readonly state: {
    readonly entities: ReadonlyArray<{
      readonly pos: ReadonlyArray<number>;
      readonly vel: ReadonlyArray<number>;
    }>;
    readonly score: number;
  };
  readonly events: ReadonlyArray<{
    readonly kind: string;
    readonly at: number;
  }>;
}

const stepAt = (t: number): Step => ({
  tick: t,
  actions: [{ yaw: 0.25 * t }, { yaw: -0.5 }, { yaw: 0.1 + t / 7 }],
  state: {
    entities: [{ pos: [t * 0.5, t * 2], vel: [1, t / 3] }],
    score: t * 10,
  },
  events: t % 10 === 0 ? [{ kind: "checkpoint", at: t }] : [],
});

export const trace = (n: number): Array<Step> => A.makeBy(n, stepAt);

export const okOf = <X, Err>(r: Result.Result<X, Err>): X =>
  Result.match(r, {
    onFailure: (e) => assert.fail(String(e)),
    onSuccess: (x) => x,
  });
