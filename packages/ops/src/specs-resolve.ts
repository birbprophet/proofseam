import { existsSync } from "node:fs";
import { registerHooks } from "node:module";
import { resolve } from "node:path";
import { pathToFileURL } from "node:url";

import * as Str from "effect/String";

registerHooks({
  resolve(id, context, next) {
    if (Str.startsWith("@proofseam/")(id)) {
      const [, pkg = "", ...parts] = Str.split("/")(id);
      const path = resolve("packages", pkg, "src", ...parts);
      return next(
        pathToFileURL(
          existsSync(path + ".ts") ? path + ".ts" : resolve(path, "index.ts")
        ).href
      );
    }
    if (
      Str.startsWith(".")(id) &&
      Str.endsWith(".test.ts")(id) &&
      context.parentURL !== undefined
    )
      return next(`${id}?wrapper=${encodeURIComponent(context.parentURL)}`);
    return next(id);
  },
});
