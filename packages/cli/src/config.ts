import * as fs from "node:fs";
import * as path from "node:path";

import * as C from "@proofseam/core/contract";
import * as E from "effect/Effect";
import * as R from "effect/Result";

import * as Sh from "./cli-shared.ts";

const cf = (code: Sh.ProofseamCliError["code"], message: string) =>
  Sh.fail({ code, message });

export interface LoadedConfig {
  readonly file: string;
  readonly config: C.ProofseamConfig;
}
export const readConfig = E.fnUntraced(function* (
  cwd: string,
  explicit: string | undefined,
  rawCwd: string = cwd
) {
  const rel =
    explicit === undefined
      ? C.PROOFSEAM_CONFIG_FILE
      : (Sh.insideCwd({ cwd, file: path.resolve(cwd, explicit) }) ??
        Sh.insideCwd({ cwd: rawCwd, file: path.resolve(rawCwd, explicit) }));
  if (rel === undefined)
    return yield* cf(
      "config",
      `Config escapes --cwd: ${explicit ?? path.resolve(cwd, C.PROOFSEAM_CONFIG_FILE)}`
    );
  const file = path.resolve(cwd, rel);
  const ok = yield* Sh.regularFile({ cwd, rel });
  if (!ok && explicit === undefined) return undefined;
  if (!ok) return yield* cf("config", `Config not found: ${explicit ?? ""}`);
  const raw = yield* E.try({
    try: () => fs.readFileSync(file, "utf8"),
    catch: () => cf("io", `Config unreadable: ${file}`),
  });
  const unique = C.parseStrictJson(raw);
  if (R.isFailure(unique))
    return yield* cf(
      "config",
      `Invalid config ${file}: ${unique.failure.message}`
    );
  const dec = C.decodeProofseamConfig(raw);
  if (R.isFailure(dec))
    return yield* cf(
      "config",
      `Invalid config ${file}: ${dec.failure.message}`
    );
  return { file, config: dec.success } satisfies LoadedConfig;
});
