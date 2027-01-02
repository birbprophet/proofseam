import { assert } from "@effect/vitest";
import * as Result from "effect/Result";

export const settled = <A, E>(r: Result.Result<A, E>): A =>
  Result.isFailure(r)
    ? assert.fail(`unexpected failure: ${String(r.failure)}`)
    : r.success;
