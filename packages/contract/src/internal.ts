import * as Arr from "effect/Array";
import { dual } from "effect/Function";
import * as Order from "effect/Order";
import * as S from "effect/Schema";

import { type Sha256Digest, sha256Digest } from "./merkle.ts";

const encodeJson = S.encodeSync(S.fromJsonString(S.Json));

export const digestOf: {
  (parts: ReadonlyArray<S.Json>): (tag: string) => Sha256Digest;
  (tag: string, parts: ReadonlyArray<S.Json>): Sha256Digest;
} = dual(2, (tag: string, parts: ReadonlyArray<S.Json>): Sha256Digest =>
  sha256Digest(encodeJson([`proofseam:${tag}`, ...parts]))
);

export const strictlySorted: {
  <A>(order: Order.Order<A>): (xs: ReadonlyArray<A>) => boolean;
  <A>(xs: ReadonlyArray<A>, order: Order.Order<A>): boolean;
} = dual(2, <A>(xs: ReadonlyArray<A>, order: Order.Order<A>): boolean =>
  Arr.every(xs, (x, i) => i === 0 || order(xs[i - 1] ?? x, x) === -1)
);

export const strictlySortedStrings = (xs: ReadonlyArray<string>): boolean =>
  strictlySorted(xs, Order.String);

export const meetsPercent: {
  (denominator: number, minPercent: number): (numerator: number) => boolean;
  (numerator: number, denominator: number, minPercent: number): boolean;
} = dual(
  3,
  (numerator: number, denominator: number, minPercent: number): boolean =>
    BigInt(numerator) * 100n >= BigInt(denominator) * BigInt(minPercent)
);
