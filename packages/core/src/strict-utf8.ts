import {
  closeSync,
  constants,
  fstatSync,
  openSync,
  readFileSync,
  realpathSync,
} from "node:fs";
import { resolve } from "node:path";

const utf8 = new TextDecoder("utf-8", { fatal: true, ignoreBOM: true });
const OPEN_NOFOLLOW =
  constants.O_RDONLY |
  constants.O_NOFOLLOW |
  ("O_NONBLOCK" in constants ? constants.O_NONBLOCK : 0);

export const decodeStrictUtf8 = (bytes: Uint8Array) => utf8.decode(bytes);

export const unlinkedPath = (file: string) => {
  const absolute = resolve(file);
  if (realpathSync.native(absolute) !== absolute)
    throw new Error(`Path traverses a symlink: ${file}`);
  return absolute;
};

export const readNoFollowBytes = (file: string) => {
  const fd = openSync(file, OPEN_NOFOLLOW);
  try {
    if (!fstatSync(fd).isFile()) throw new Error(`Not a regular file: ${file}`);
    return readFileSync(fd);
  } finally {
    closeSync(fd);
  }
};

export const readUnlinkedBytes = (file: string) =>
  readNoFollowBytes(unlinkedPath(file));

export const readUtf8Strict = (file: string | number) =>
  decodeStrictUtf8(
    typeof file === "number" ? readFileSync(file) : readUnlinkedBytes(file)
  );
