import * as S from "effect/Schema";

import * as C from "../../contract/index.ts";

export const canonical = S.encodeSync(S.fromJsonString(S.Unknown));
export const digest = (value: S.Json) => C.sha256Digest(canonical(value));
export const strict = { onExcessProperty: "error" } as const;
