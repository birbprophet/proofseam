import { exhaustive as runAll } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";

type VoidSuccess<A> = [A] extends [void]
  ? 0 extends 1 & A
    ? {
        readonly __propMustReturnVoid: "prop must return Effect<void>, not Effect<any>";
      }
    : unknown
  : { readonly __propMustReturnVoid: A };

export const exhaustive = <
  const V extends Readonly<Record<string, unknown>>,
  A,
  E,
  R,
>({
  axes,
  prop,
}: {
  readonly axes: { readonly [K in keyof V]: ReadonlyArray<V[K]> };
  readonly prop: (
    combination: V
  ) => Effect.Effect<A, E, R> & VoidSuccess<NoInfer<A>>;
}) =>
  Effect.suspend(() => {
    let failed = false;
    return runAll<V, void, E, R>({
      axes,
      prop: (combination) =>
        Effect.suspend((): Effect.Effect<void, E, R> =>
          failed
            ? Effect.void
            : Effect.flatMap(
                Effect.onError(
                  Effect.suspend(() => prop(combination)),
                  () =>
                    Effect.sync(() => {
                      failed = true;
                    })
                ),
                (value) => {
                  if (value === undefined) return Effect.void;
                  failed = true;
                  return Effect.die(
                    new Error(
                      `exhaustive prop must return void, got ${typeof value}`
                    )
                  );
                }
              )
        ),
    });
  });
