import { lstatSync, readFileSync, realpathSync } from "node:fs";
import { resolve } from "node:path";

const utf8 = new TextDecoder("utf-8", { fatal: true, ignoreBOM: true });

export const decodeStrictUtf8 = (bytes: Uint8Array) => utf8.decode(bytes);

export const unlinkedPath = (file: string) => {
  const absolute = resolve(file);
  if (realpathSync.native(absolute) !== absolute)
    throw new Error(`Path traverses a symlink: ${file}`);
  return absolute;
};

export const readUnlinkedBytes = (file: string) => {
  const absolute = unlinkedPath(file);
  if (!lstatSync(absolute).isFile())
    throw new Error(`Not a regular file: ${file}`);
  return readFileSync(absolute);
};

export const readUtf8Strict = (file: string | number) =>
  decodeStrictUtf8(
    typeof file === "number" ? readFileSync(file) : readUnlinkedBytes(file)
  );
