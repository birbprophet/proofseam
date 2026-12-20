import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import { WellFormedString } from "./text.ts";

export const PROOFSEAM_CONFIG_FILE = "proofseam.json";
export const MAX_CRATE_FILE_BYTES = 2_097_152;

const confined = (p: string) =>
  !Str.startsWith("/")(p) &&
  !Str.includes("\\")(p) &&
  !Str.includes("\0")(p) &&
  !/^[A-Za-z]:/u.test(p) &&
  !Arr.contains(Str.split("/")(p), "..");

export const RepoRelativePath = WellFormedString.check(
  Schema.makeFilter((p: string) => confined(p) || "path escapes repo root")
).pipe(Schema.brand("RepoRelativePath"));
export type RepoRelativePath = typeof RepoRelativePath.Type;

export const ProofseamMode = Schema.Literals(["advisory", "gate"]);
export type ProofseamMode = typeof ProofseamMode.Type;

export const WitnessConfig = Schema.Struct({
  specRoots: Schema.optionalKey(Schema.Array(RepoRelativePath)),
  baseline: Schema.optionalKey(RepoRelativePath),
  immutability: Schema.optionalKey(Schema.Boolean),
  theorems: Schema.optionalKey(Schema.Array(WellFormedString)),
});
export type WitnessConfig = typeof WitnessConfig.Type;

export const RealizeCrateConfig = Schema.Struct({
  path: RepoRelativePath,
  trimWorkspace: Schema.optionalKey(Schema.Boolean),
  excludeCfgTest: Schema.optionalKey(Schema.Boolean),
  maxFileBytes: Schema.optionalKey(
    Schema.Int.check(
      Schema.isBetween({ minimum: 1, maximum: MAX_CRATE_FILE_BYTES })
    )
  ),
});
export type RealizeCrateConfig = typeof RealizeCrateConfig.Type;

export const RealizeConfig = Schema.Struct({
  crates: Schema.Array(RealizeCrateConfig),
});
export type RealizeConfig = typeof RealizeConfig.Type;

export const ProofseamConfig = Schema.Struct({
  version: Schema.Literal(1),
  mode: ProofseamMode.pipe(
    Schema.withDecodingDefaultKey(Effect.succeed("advisory" as const))
  ),
  witness: Schema.optionalKey(WitnessConfig),
  realize: Schema.optionalKey(RealizeConfig),
});
export type ProofseamConfig = typeof ProofseamConfig.Type;

export const ProofseamConfigJson = Schema.fromJsonString(ProofseamConfig);

export const decodeProofseamConfig = (raw: string) =>
  Schema.decodeResult(ProofseamConfigJson)(raw, {
    onExcessProperty: "error",
  });
