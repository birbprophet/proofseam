import * as NodeChildProcessSpawner from "@effect/platform-node/NodeChildProcessSpawner";
import * as NodeFileSystem from "@effect/platform-node/NodeFileSystem";
import * as NodePath from "@effect/platform-node/NodePath";
import * as Clock from "effect/Clock";
import * as Def from "effect/Deferred";
import * as E from "effect/Effect";
import * as Layer from "effect/Layer";
import * as Num from "effect/Number";
import * as Option from "effect/Option";
import type * as PE from "effect/PlatformError";
import type { ChildProcessSpawner } from "effect/process";
import * as Ref from "effect/Ref";
import * as Scope from "effect/Scope";
import * as Stream from "effect/Stream";
import * as Str from "effect/String";

import {
  type BwrapStatus,
  ProcExecError,
  type ProcInput,
  UnstartedError,
} from "./proc-fs.ts";

const RELAUNCH_LIMIT = 8;
const DIAGNOSTIC_LIMIT_MS = 1000;
export const STAGE_LIMIT_MS = 30_000;

export const LIVE_CLOCK = Clock.Clock.defaultValue();
export const SPAWN_CTX = E.runSync(
  E.cached(
    E.uninterruptible(
      E.suspend(() =>
        Layer.buildWithScope(
          NodeChildProcessSpawner.layer.pipe(
            Layer.provide(Layer.mergeAll(NodeFileSystem.layer, NodePath.layer))
          ),
          Scope.makeUnsafe()
        )
      )
    )
  )
);

export const relaunchUnstarted = <A, R>(
  launch: E.Effect<A, ProcExecError | UnstartedError, R>
): E.Effect<A, ProcExecError, R> =>
  launch.pipe(
    E.retry({
      times: RELAUNCH_LIMIT,
      while: (e) => e._tag === "UnstartedError",
    }),
    E.catchTag("UnstartedError", (cause) =>
      E.fail(ProcExecError.make({ message: cause.message, cause }))
    )
  );

const nanosToMs = (delta: bigint): number =>
  delta <= 0n ? 0 : Number(delta / 1_000_000n);

const diagnoseFillFailure = (input: {
  readonly e: ProcExecError;
  readonly h: ChildProcessSpawner.ChildProcessHandle;
  readonly printed: Def.Deferred<string>;
  readonly reported: Def.Deferred<string>;
  readonly readStatus: (text: string) => BwrapStatus;
  readonly lostGone: string;
  readonly lostUnreported: string;
}) =>
  E.gen(function* () {
    const settled = (d: Def.Deferred<string>) =>
      Def.await(d).pipe(E.timeoutOption(DIAGNOSTIC_LIMIT_MS));
    const text = yield* settled(input.printed);
    const seen = yield* settled(input.reported).pipe(
      E.map(Option.map(input.readStatus))
    );
    const exit = yield* input.h.exitStatus.pipe(
      E.timeoutOption(DIAGNOSTIC_LIMIT_MS),
      E.orElseSucceed(() => Option.none())
    );
    const exited =
      Option.isSome(exit) &&
      (input.e.cause === input.lostGone ||
        input.e.cause === input.lostUnreported);
    const unstarted =
      exited &&
      Option.isSome(seen) &&
      (seen.value === "silent" || seen.value === "forked");
    return yield* (unstarted ? UnstartedError : ProcExecError).make({
      message: `${input.e.message}: ${Str.trim(Option.getOrElse(text, () => ""))}`,
      cause: input.e,
    });
  });

const readStatusFd = (input: {
  readonly h: ChildProcessSpawner.ChildProcessHandle;
  readonly statusFd: number;
  readonly forked: Def.Deferred<string>;
  readonly reported: Def.Deferred<string>;
  readonly mapErr: <A, R>(
    self: E.Effect<A, PE.PlatformError, R>
  ) => E.Effect<A, ProcExecError, R>;
}) =>
  E.suspend(() => {
    let text = "";
    return input.h.getOutputFd(input.statusFd).pipe(
      Stream.decodeText(),
      Stream.runForEach((part) => {
        text += part;
        const [head, rest] = Str.split("\n")(text);
        return rest === undefined ? E.void : Def.succeed(input.forked, head);
      }),
      input.mapErr,
      E.andThen(E.suspend(() => Def.succeed(input.forked, text))),
      E.andThen(E.suspend(() => Def.succeed(input.reported, text)))
    );
  });

const runWatchdog = <Res>(input: {
  readonly i: ProcInput;
  readonly ms: number;
  readonly staged: Def.Deferred<void>;
  readonly partial: { stdout: string; stderr: string };
  readonly spawn: (
    next: ProcInput
  ) => E.Effect<
    Res,
    ProcExecError | UnstartedError,
    ChildProcessSpawner.ChildProcessSpawner
  >;
}) =>
  E.gen(function* () {
    const { i, ms, staged, partial, spawn } = input;
    const maxMs = i.maxTimeoutMs ?? ms;
    const stallMs = Math.min(i.stallTimeoutMs ?? ms, maxMs);
    if (
      !Number.isFinite(maxMs) ||
      maxMs <= 0 ||
      !Number.isFinite(stallMs) ||
      stallMs <= 0
    )
      return yield* ProcExecError.make({
        message: `Invalid timeout limits: stallTimeoutMs=${String(i.stallTimeoutMs)} maxTimeoutMs=${String(maxMs)}`,
      });
    const pollMs = Num.clamp(
      Math.floor(i.pollIntervalMs ?? Math.min(stallMs, maxMs, 25)),
      { minimum: 1, maximum: 250 }
    );
    const startRef = yield* Ref.make<bigint | null>(null);
    const lastRef = yield* Ref.make<bigint | null>(null);
    const countRef = yield* Ref.make(0);
    const recordProgress = (bytes: number) =>
      E.gen(function* () {
        const now = yield* Clock.monotonicTimeNanos;
        yield* Ref.set(lastRef, now);
        yield* Ref.update(countRef, Num.increment);
        if (i.onProgress !== undefined) yield* i.onProgress(bytes);
      });
    const expired = E.gen(function* () {
      yield* Def.await(staged).pipe(E.timeoutOption(STAGE_LIMIT_MS));
      const start = yield* Clock.monotonicTimeNanos;
      yield* Ref.set(startRef, start);
      yield* Ref.update(lastRef, (cur) => cur ?? start);
      const loop = E.suspend((): E.Effect<never, ProcExecError> =>
        E.gen(function* () {
          const now = yield* Clock.monotonicTimeNanos;
          const elapsed = nanosToMs(now - start);
          const last = (yield* Ref.get(lastRef)) ?? start;
          const idle = nanosToMs(now - last);
          const progressEvents = yield* Ref.get(countRef);
          if (elapsed >= maxMs)
            return yield* ProcExecError.make({
              message: `Command timed out (hard_ceiling) after ${String(maxMs)}ms: ${i.cmd}`,
              timedOut: true,
              timeoutKind: "hard_ceiling",
              progressEvents,
              ...(partial.stdout !== ""
                ? { partialStdout: partial.stdout }
                : {}),
              ...(partial.stderr !== ""
                ? { partialStderr: partial.stderr }
                : {}),
            });
          if (idle >= stallMs)
            return yield* ProcExecError.make({
              message: `Command timed out (stalled) after ${String(stallMs)}ms without progress: ${i.cmd}`,
              timedOut: true,
              timeoutKind: "stalled",
              progressEvents,
              ...(partial.stdout !== ""
                ? { partialStdout: partial.stdout }
                : {}),
              ...(partial.stderr !== ""
                ? { partialStderr: partial.stderr }
                : {}),
            });
          const wait = Math.max(
            1,
            Math.min(pollMs, maxMs - elapsed, stallMs - idle)
          );
          yield* E.sleep(wait);
          return yield* loop;
        })
      );
      return yield* loop;
    });
    return yield* E.raceFirst(
      relaunchUnstarted(spawn({ ...i, onProgress: recordProgress })),
      expired
    );
  });

export const procWatchdogOps = {
  diagnoseFillFailure,
  readStatusFd,
  runWatchdog,
};
