import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { NonBlankWellFormedString as NB } from "../../seam-value.ts";
import { isConfinedPath } from "../../source-glob.ts";
import { Nat } from "../../text.ts";

export const ARCH_SEAMS_SCHEMA_VERSION = "arch-seams/1" as const;
export const FFI_MANIFEST_SCHEMA_VERSION = "ffi-manifest/1" as const;
export const ASSET_MANIFEST_SCHEMA_VERSION = "asset-manifest/1" as const;

export const ARCH_SEAM_TOML_SECTIONS = [
  "spec-code-twin",
  "cross-lang-schema",
  "capability-isolation",
  "resource-registry",
  "workflow-ffi",
] as const;

export const MAX_ARCH_SEAM_ENTRIES = 64;
export const MAX_ARCH_SEAM_SOURCES = 256;
export const MAX_ARCH_SEAM_SOURCE_CHARS = 262_144;
export const MAX_ARCH_SEAM_NAME_LENGTH = 128;
export const MAX_ARCH_SEAM_PATH_LENGTH = 512;
export const MAX_ARCH_SEAM_ITEMS = 128;
export const MAX_ARCH_SEAM_TRACE_STEPS = 4096;
export const MAX_ARCH_SEAM_TOML_CHARS = 262_144;
export const MAX_ARCH_SEAM_FORBIDDEN_SCAN_NODES = 100_000;

export const FORBIDDEN_ARCH_KEYS: ReadonlySet<string> = new Set([
  "__proto__",
  "constructor",
  "prototype",
]);

export const LEGACY_JSON_SETTINGS: ReadonlySet<string> = new Set([
  "version",
  "mode",
  "witness",
  "realize",
  "verifier",
  "gates",
  "contractLocks",
  "traceChecks",
  "coverage",
]);

export const sortStrings = (xs: ReadonlyArray<string>): ReadonlyArray<string> =>
  Arr.sort(xs, Order.String);

export const StrictNat = Nat.check(
  S.makeFilter((n: number) => !Object.is(n, -0) || "count cannot be -0")
);

export const WellFormedNoNul = S.String.check(
  S.makeFilter(
    (s: string) =>
      (s.isWellFormed() && !Str.includes("\0")(s)) ||
      "text must be well-formed UTF-16 without NUL"
  )
);

export const ArchSeamName = NB.check(
  S.makeFilter(
    (s: string) =>
      (s.length <= MAX_ARCH_SEAM_NAME_LENGTH &&
        /^[a-zA-Z][a-zA-Z0-9_-]*$/u.test(s) &&
        !FORBIDDEN_ARCH_KEYS.has(s)) ||
      "seam name must start with a letter and contain only [a-zA-Z0-9_-]"
  )
);
export type ArchSeamName = typeof ArchSeamName.Type;

export const ArchIdent = NB.check(
  S.makeFilter(
    (s: string) =>
      (Str.trim(s) === s &&
        s.length <= MAX_ARCH_SEAM_NAME_LENGTH &&
        !FORBIDDEN_ARCH_KEYS.has(s)) ||
      "identifier must be trimmed, non-reserved, and within length limit"
  )
);
export type ArchIdent = typeof ArchIdent.Type;

const PATH_PART = /^(?!\.{1,2}$)[A-Za-z0-9_@.+-]+$/u;
export const ArchRepoPath = NB.check(
  S.makeFilter(
    (p: string) =>
      (p.length <= MAX_ARCH_SEAM_PATH_LENGTH &&
        isConfinedPath(p) &&
        Arr.every(Str.split("/")(p), (part) => PATH_PART.test(part))) ||
      "path must be a normalized repo-relative file"
  )
);
export type ArchRepoPath = typeof ArchRepoPath.Type;

export const ArchGlobPattern = NB.check(
  S.makeFilter(
    (p: string) =>
      (p.length <= MAX_ARCH_SEAM_PATH_LENGTH &&
        !Str.startsWith("/")(p) &&
        !Str.includes("\\")(p) &&
        !Str.includes("\0")(p) &&
        !Arr.contains(Str.split("/")(p), "..") &&
        !Arr.some(Str.split("/")(p), (seg) => seg === "" || seg === ".")) ||
      "glob pattern must be repo-confined without empty or traversal segments"
  )
);
export type ArchGlobPattern = typeof ArchGlobPattern.Type;

export const ArchGitCommitSha = NB.check(
  S.makeFilter(
    (s: string) =>
      /^[0-9a-f]{40}$/u.test(s) ||
      "commit SHA must be 40 lowercase hex characters"
  )
);
export type ArchGitCommitSha = typeof ArchGitCommitSha.Type;
