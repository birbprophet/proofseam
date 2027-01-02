import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { bunParseJsonlExact } from "../../bun-runtime.ts";
import * as C from "../../contract/index.ts";
import { canonical } from "./encoding.ts";
import { nanodaQuorumPins } from "./pins.ts";
import { type ExportIndex, makeReader } from "./reader.ts";

const { isRecord } = nanodaQuorumPins;
const parse = S.decodeUnknownOption(S.fromJsonString(S.Json));
export const LeanExportArtifact = S.Struct({
  payload: C.WellFormedString,
  expectedDigest: C.Sha256Digest,
});
export type LeanExportArtifact = typeof LeanExportArtifact.Type;
const isLeanExportArtifact = S.is(LeanExportArtifact);
interface CachedExport {
  readonly payload: string;
  readonly expectedDigest: C.Sha256Digest;
  readonly hasIndex: boolean;
  readonly index: ExportIndex;
}
const exportCache = new WeakMap<object, CachedExport>();
const cloneExportIndex = (
  src: ExportIndex,
  collectIndex: boolean
): ExportIndex => ({
  decls: new Map(collectIndex ? src.decls : []),
  theorems: new Set(src.theorems),
  axioms: new Set(src.axioms),
});
export const parseLeanExportArtifact = ({
  artifact,
  collectIndex,
}: {
  readonly artifact: LeanExportArtifact;
  readonly collectIndex: boolean;
}): ExportIndex | undefined => {
  if (!isRecord(artifact)) return undefined;
  const payload = artifact.payload;
  const expectedDigest = artifact.expectedDigest;
  if (!isLeanExportArtifact({ payload, expectedDigest })) return undefined;
  const cached = exportCache.get(artifact);
  if (
    cached !== undefined &&
    cached.payload === payload &&
    cached.expectedDigest === expectedDigest &&
    (!collectIndex || cached.hasIndex)
  )
    return cloneExportIndex(cached.index, collectIndex);
  if (
    C.sha256Digest(payload) !== expectedDigest ||
    !Str.endsWith(payload, "\n")
  )
    return undefined;
  const lines = Str.split(Str.slice(payload, 0, -1), "\n");
  const fast = bunParseJsonlExact({
    text: payload,
    expectedCount: lines.length,
  });
  const reader = makeReader(collectIndex);
  const ok =
    Arr.every(lines, (line, index) => {
      let value: unknown;
      if (fast !== undefined) {
        value = fast[index];
        if (canonical(value) !== line) return false;
      } else {
        const json = parse(line);
        if (Option.isNone(json) || canonical(json.value) !== line) return false;
        value = json.value;
      }
      if (index === 0) return reader.header(value);
      return reader.read(value);
    }) && reader.complete();
  if (!ok) return undefined;
  for (const entry of reader.index.decls.values()) {
    Object.freeze(entry.deps);
    Object.freeze(entry);
  }
  exportCache.set(artifact, {
    payload,
    expectedDigest,
    hasIndex: collectIndex,
    index: reader.index,
  });
  return cloneExportIndex(reader.index, collectIndex);
};
export const validateLeanExportArtifact = (
  artifact: LeanExportArtifact
): boolean =>
  parseLeanExportArtifact({ artifact, collectIndex: false }) !== undefined;
