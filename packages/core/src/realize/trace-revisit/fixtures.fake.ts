import * as C from "@proofseam/core/contract";

const REF_DIGEST = C.sha256Digest("ref-entrypoint-v1");

const PORT_DIGEST = C.sha256Digest("port-entrypoint-v1");

export const baseOpts = {
  seamId: "clonkers-replay",
  reference: { entrypoint: "ref.ts", digest: REF_DIGEST },
  port: { entrypoint: "port.ts", digest: PORT_DIGEST },
} as const;

export const liveDigests = new Map<string, string>([
  ["ref.ts", REF_DIGEST],
  ["port.ts", PORT_DIGEST],
]);

export const protoObj = (
  key: "__proto__" | "constructor" | "prototype"
): unknown => {
  const out = { x: 1 };
  Object.defineProperty(out, key, {
    value: { bad: true },
    enumerable: true,
    configurable: true,
    writable: true,
  });
  return out;
};
