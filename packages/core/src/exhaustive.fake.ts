import {
  exhaustive as runAll,
  type VoidSuccess,
} from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";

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
    return runAll({
      axes,
      prop: (combination) =>
        Effect.suspend(() =>
          failed
            ? Effect.void
            : Effect.onError(
                Effect.suspend(() => prop(combination)),
                () =>
                  Effect.sync(() => {
                    failed = true;
                  })
              )
        ),
    });
  });
