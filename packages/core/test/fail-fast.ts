import * as Effect from "effect/Effect";

export const failFast = <A, B, E, R>(
  prop: (value: A) => Effect.Effect<B, E, R>
) => {
  let failed = false;
  return (value: A) =>
    Effect.suspend(() =>
      failed
        ? Effect.die(new Error("skipped after an earlier failure"))
        : Effect.onError(prop(value), () =>
            Effect.sync(() => {
              failed = true;
            })
          )
    );
};
