import * as fs from "node:fs";
import * as path from "node:path";

import * as C from "@proofseam/core/contract";
import * as W from "@proofseam/core/witness";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as Rec from "effect/Record";
import * as R from "effect/Result";

import * as Sh from "./cli-shared.ts";

const cf = (code: Sh.ProofseamCliError["code"], message: string) =>
  Sh.fail({ code, message });
const hasToml = (p: string) =>
  fs.lstatSync(p, { throwIfNoEntry: false }) !== undefined;
export interface DeclaredTomlSeams {
  readonly traceDiffs: ReadonlyArray<string>;
  readonly archSeams: ReadonlyArray<string>;
}
export const readDeclaredTomlSeams = (input: {
  readonly cwd: string;
  readonly jsonFile?: string | undefined;
}): E.Effect<DeclaredTomlSeams, Sh.ProofseamCliError> =>
  E.gen(function* () {
    const first = path.resolve(input.cwd, "proofseam.toml");
    const second =
      input.jsonFile === undefined
        ? undefined
        : path.resolve(path.dirname(input.jsonFile), "proofseam.toml");
    if (!hasToml(first) && (second === undefined || !hasToml(second)))
      return { traceDiffs: [], archSeams: [] };
    const Rl = yield* E.promise(() => import("@proofseam/core/realize"));
    const pair = Rl.inspectConfigPairAt({
      cwd: input.cwd,
      ...(input.jsonFile === undefined ? {} : { jsonFile: input.jsonFile }),
    });
    if (R.isFailure(pair))
      return yield* cf(
        pair.failure.code === "io" ? "io" : "config",
        pair.failure.message
      );
    return {
      traceDiffs: A.map(pair.success?.traceDiffs ?? [], (d) => d.name),
      archSeams: pair.success?.archSeams ?? [],
    };
  });
const checkPair = (cwd: string, jsonFile?: string) =>
  E.asVoid(readDeclaredTomlSeams({ cwd, jsonFile }));

export interface LoadedConfig {
  readonly file: string;
  readonly config: C.ProofseamConfig;
}
export const readConfigSnapshot = E.fnUntraced(function* (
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
  if (!ok && explicit === undefined) {
    yield* checkPair(cwd);
    return undefined;
  }
  if (!ok) return yield* cf("config", `Config not found: ${explicit ?? ""}`);
  yield* checkPair(cwd, file);
  const raw = yield* E.try({
    try: () => Sh.readUtf8Strict(file),
    catch: () => cf("io", `Config unreadable: ${file}`),
  });
  const parsed = C.parseStrictJson(raw);
  let toDecode = raw;
  let coverage: W.CoverageConfig | undefined;
  const asRec = (v: unknown): Sh.AnyRec | undefined =>
    Sh.isRec(v) ? v : undefined;
  const obj = R.isSuccess(parsed) ? asRec(parsed.success) : undefined;
  if (obj !== undefined) {
    if (Rec.has(obj, "coverage")) {
      const covRes = W.decodeCoverageConfigUnknown(obj["coverage"]);
      if (R.isFailure(covRes))
        return yield* cf(
          "config",
          `Invalid coverage config ${file}: ${covRes.failure}`
        );
      coverage = covRes.success;
      const rest: Sh.AnyRec = {};
      for (const key of Rec.keys(obj)) {
        if (key === "coverage") continue;
        if (key === "__proto__" || key === "constructor" || key === "prototype")
          return yield* cf(
            "config",
            `Invalid config ${file}: forbidden key "${key}"`
          );
        rest[key] = obj[key];
      }
      toDecode = yield* E.try({
        try: () => Sh.encJson(rest),
        catch: () => cf("config", `Invalid config ${file}: unencodable JSON`),
      });
    }
  }
  const dec = C.decodeProofseamConfig(toDecode);
  return { file, dec, raw: obj, coverage, digest: C.sha256Digest(raw) };
});
export const readConfig = E.fnUntraced(function* (
  cwd: string,
  explicit: string | undefined,
  rawCwd: string = cwd
) {
  const snapshot = yield* readConfigSnapshot(cwd, explicit, rawCwd);
  if (snapshot === undefined) return undefined;
  const { file, dec } = snapshot;
  if (R.isFailure(dec))
    return yield* cf(
      "config",
      `Invalid config ${file}: ${dec.failure.message}`
    );
  return { file, config: dec.success } satisfies LoadedConfig;
});
