import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";

import {
  runTraceCommand,
  runTraceDiffCommands as runBase,
  type TraceCommandOptions,
  type TraceCommandSide,
} from "./trace-diff.ts";

const isRec = (v: unknown): v is Record<string, unknown> =>
  typeof v === "object" && v !== null && !Arr.isArray(v);

const sideOf = (value: unknown): TraceCommandSide | undefined => {
  if (!isRec(value)) return undefined;
  const side = isRec(value["port"]) ? value["port"] : value;
  if (typeof side["command"] !== "string") return undefined;
  return typeof side["entry"] === "string"
    ? { command: side["command"], entry: side["entry"] }
    : { command: side["command"] };
};

export const runTraceDiffCommands = Effect.fn("Realize.runTraceDiffCommands")(
  function* (options: TraceCommandOptions) {
    const side = sideOf(options.negativeControl);
    if (side === undefined) return yield* runBase(options);
    const negative = yield* runTraceCommand({
      ...side,
      cwd: options.cwd,
      label: "negative control",
      seed: options.seed,
      maxTicks: options.maxTicks,
      timeoutMs: options.timeoutMs,
    });
    return yield* runBase({
      ...options,
      negativeControl: { portSteps: negative.steps, port: negative.entry },
    });
  }
);
