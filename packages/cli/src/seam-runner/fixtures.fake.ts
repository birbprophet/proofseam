import * as fs from "node:fs";
import * as path from "node:path";

export const VALID_WASM = new Uint8Array([
  0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, 0x01, 0x04,
]);
export const VALID_OLEAN = new Uint8Array([
  0x6f, 0x6c, 0x65, 0x61, 0x6e, 0x04, 0x00, 0x01, 0x02,
]);
export const VALID_ELF = new Uint8Array([
  0x7f, 0x45, 0x4c, 0x46, 0x02, 0x01, 0x01, 0x00,
]);

export const writeBytes = (input: {
  readonly root: string;
  readonly rel: string;
  readonly bytes: Uint8Array;
  readonly mode?: number;
}) => {
  const mode = input.mode ?? 0o644;
  const full = path.join(input.root, input.rel);
  fs.mkdirSync(path.dirname(full), { recursive: true });
  fs.writeFileSync(full, input.bytes, { mode });
  fs.chmodSync(full, mode);
  return full;
};
