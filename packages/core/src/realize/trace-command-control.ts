import * as Effect from "effect/Effect";

import { isRec } from "./proc.ts";
import {
  runTraceCommand,
  runTraceDiffCommands as runBase,
  type TraceCommandOptions,
  type TraceCommandSide,
} from "./trace-diff.ts";

const sideOf = (v: unknown): TraceCommandSide | undefined => {
  if (!isRec(v)) return undefined;
  const s = isRec(v["port"]) ? v["port"] : v;
  if (typeof s["command"] !== "string") return undefined;
  return typeof s["entry"] === "string"
    ? { command: s["command"], entry: s["entry"] }
    : { command: s["command"] };
};

export const runTraceDiffCommands = Effect.fn("Realize.runTraceDiffCommands")(
  function* (options: TraceCommandOptions) {
    const side = sideOf(options.negativeControl);
    if (side === undefined) return yield* runBase(options);
    const neg = yield* runTraceCommand({
      ...side,
      cwd: options.cwd,
      label: "negative control",
      seed: options.seed,
      maxTicks: options.maxTicks,
      timeoutMs: options.timeoutMs,
    });
    return yield* runBase({
      ...options,
      negativeControl: { portSteps: neg.steps, port: neg.entry },
    });
  }
);
