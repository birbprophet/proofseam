import { Effect } from "effect";
import * as Arr from "effect/Array";
import * as Option from "effect/Option";

import { labels } from "./lab.ts";
import records from "./records.json" with { type: "json" };

type Key = keyof typeof records;

interface ModelContextTool {
  readonly name: string;
  readonly description: string;
  readonly inputSchema: {
    readonly type: "object";
    readonly properties: Readonly<
      Record<string, { readonly type: string; readonly description: string }>
    >;
    readonly required?: ReadonlyArray<string>;
  };
  readonly execute: (input: { readonly key?: unknown }) => Promise<unknown>;
}

interface ModelContextContainer {
  readonly registerTool?: (tool: ModelContextTool) => void;
}

interface DocumentWithModelContext extends Document {
  readonly modelContext?: ModelContextContainer;
}

interface NavigatorWithModelContext extends Navigator {
  readonly modelContext?: ModelContextContainer;
}

export const registerWebMcpTools = (keys: readonly (readonly Key[])[]) => {
  const docWithModel: DocumentWithModelContext = document;
  const navWithModel: NavigatorWithModelContext = navigator;
  const registerTool =
    docWithModel.modelContext?.registerTool ??
    navWithModel.modelContext?.registerTool;
  if (typeof registerTool !== "function") return;
  const flatKeys = keys.flat();
  registerTool({
    name: "list_examples",
    description: "List all recorded Lean 4 specification-drift examples.",
    inputSchema: { type: "object", properties: {} },
    execute: () =>
      Effect.runPromise(
        Effect.succeed({
          examples: Arr.map(flatKeys, (k) => ({
            key: k,
            label: labels[k],
            code: records[k].code,
          })),
        })
      ),
  });
  registerTool({
    name: "get_example",
    description: "Fetch one recorded Lean 4 specification-drift example.",
    inputSchema: {
      type: "object",
      properties: {
        key: { type: "string", description: "Example key such as onlyif" },
      },
      required: ["key"],
    },
    execute: (input) => {
      const requested = typeof input.key === "string" ? input.key : "";
      const match = Option.getOrUndefined(
        Arr.findFirst(flatKeys, (k) => k === requested)
      );
      return Effect.runPromise(
        Effect.succeed(
          match === undefined
            ? { error: `Unknown example key: ${requested}` }
            : { key: match, ...records[match] }
        )
      );
    },
  });
};
