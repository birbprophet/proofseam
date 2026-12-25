import { exhaustive as runAll } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";

export const exhaustive = <
  const V extends Readonly<Record<string, unknown>>,
  E,
  R,
>({
  axes,
  prop,
}: {
  readonly axes: { readonly [K in keyof V]: ReadonlyArray<V[K]> };
  readonly prop: (combination: V) => Effect.Effect<void, E, R>;
}) =>
  Effect.suspend(() => {
    let failed = false;
    return runAll<V, E, R>({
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
