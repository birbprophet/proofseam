import * as P from "node:path";

import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import * as C from "../contract/index.ts";
import { readUtf8Strict, unlinkedPath } from "../strict-utf8.ts";
import { mkErr, STD_AX, VerifierError } from "./types.ts";
import { isForbiddenKernelAxiom } from "./verdict-axioms.ts";

export const LAKE_MANIFEST_LOCK_SCHEMA_VERSION =
  "lake-manifest-lock/1" as const;

const FORBIDDEN_KEYS = new Set(["__proto__", "constructor", "prototype"]);
const FULL_SHA_RE = /^[0-9a-f]{40}$/u;
const SAFE_PKG_NAME_RE = /^[A-Za-z0-9_.-]+$/u;
const SAFE_REL_PATH_RE =
  /^(?![\\/])(?!.*\.\.(?:[\\/]|$))(?!.*[\0\r\n])[^\0\r\n]+$/u;
const AENEAS_URL_RE = /\/aeneas(?:[./]|$)/iu;

const decodeJson = Schema.decodeUnknownResult(
  Schema.fromJsonString(Schema.Unknown)
);

const isRec = (v: unknown): v is Record<string, unknown> =>
  typeof v === "object" && v !== null && !Arr.isArray(v);

const hasForbiddenKey = (v: unknown, depth = 0): boolean => {
  if (depth > 32) return true;
  if (Arr.isArray(v))
    return Arr.some(v, (item) => hasForbiddenKey(item, depth + 1));
  if (!isRec(v)) return false;
  for (const key of Object.getOwnPropertyNames(v)) {
    if (FORBIDDEN_KEYS.has(key)) return true;
    if (hasForbiddenKey(v[key], depth + 1)) return true;
  }
  return false;
};

const isOptString = (v: unknown): v is string | null | undefined =>
  v === undefined || v === null || typeof v === "string";

const isAeneasPackage = (name: string, url?: string): boolean => {
  const n = Str.toLowerCase(name);
  if (n === "aeneas" || Str.startsWith("aeneas")(n)) return true;
  return url !== undefined && AENEAS_URL_RE.test(url);
};

export interface LakeManifestPackage {
  readonly name: string;
  readonly type: "git" | "path";
  readonly url?: string;
  readonly path?: string;
  readonly rev?: string;
  readonly inputRev?: string;
  readonly subDir?: string;
  readonly inherited: boolean;
  readonly isAeneas: boolean;
}

export interface LakeManifestLock {
  readonly schemaVersion: typeof LAKE_MANIFEST_LOCK_SCHEMA_VERSION;
  readonly manifestVersion: string;
  readonly projectName: string;
  readonly packagesDir: string;
  readonly fixedToolchain: boolean;
  readonly packages: ReadonlyArray<LakeManifestPackage>;
  readonly aeneasPackages: ReadonlyArray<LakeManifestPackage>;
  readonly manifestDigest: C.Sha256Digest;
}

const manifestErr = (
  moduleName: string,
  message: string,
  code: VerifierError["code"] = "invalid-input"
) => Result.fail(mkErr({ m: moduleName, msg: message, code }));

const parsePackage = (
  raw: unknown,
  idx: number,
  moduleName: string
): Result.Result<LakeManifestPackage, VerifierError> => {
  const at = `lake-manifest.json packages[${String(idx)}]`;
  if (!isRec(raw)) return manifestErr(moduleName, `${at} must be an object`);
  const { name, type, url, dir, rev, inputRev, subDir, inherited } = raw;
  if (typeof name !== "string" || !SAFE_PKG_NAME_RE.test(name))
    return manifestErr(moduleName, `${at}.name is missing or invalid`);
  if (type !== "git" && type !== "path")
    return manifestErr(
      moduleName,
      `${at}.type must be "git" or "path" for package ${name}`
    );
  if (inherited !== undefined && typeof inherited !== "boolean")
    return manifestErr(
      moduleName,
      `${at}.inherited must be boolean for package ${name}`
    );
  if (!isOptString(subDir))
    return manifestErr(
      moduleName,
      `${at}.subDir must be string or null for package ${name}`
    );
  if (
    typeof subDir === "string" &&
    subDir !== "" &&
    !SAFE_REL_PATH_RE.test(subDir)
  )
    return manifestErr(
      moduleName,
      `${at}.subDir escapes package root for package ${name}`
    );
  if (type === "git") {
    if (typeof url !== "string" || url === "" || /[\0\r\n]/u.test(url))
      return manifestErr(
        moduleName,
        `${at}.url is missing or invalid for git package ${name}`
      );
    if (typeof rev !== "string" || !FULL_SHA_RE.test(rev))
      return manifestErr(
        moduleName,
        `${at}.rev must be a 40-character lowercase hex commit SHA for git package ${name}`
      );
    if (!isOptString(inputRev))
      return manifestErr(
        moduleName,
        `${at}.inputRev must be string or null for git package ${name}`
      );
    return Result.succeed({
      name,
      type,
      url,
      rev,
      ...(typeof inputRev === "string" && inputRev !== "" ? { inputRev } : {}),
      ...(typeof subDir === "string" && subDir !== "" ? { subDir } : {}),
      inherited: inherited === true,
      isAeneas: isAeneasPackage(name, url),
    });
  }
  if (typeof dir !== "string" || !SAFE_REL_PATH_RE.test(dir))
    return manifestErr(
      moduleName,
      `${at}.dir is missing, absolute, or escapes project root for path package ${name}`
    );
  return Result.succeed({
    name,
    type,
    path: dir,
    ...(typeof subDir === "string" && subDir !== "" ? { subDir } : {}),
    inherited: inherited === true,
    isAeneas: isAeneasPackage(name),
  });
};

export const parseLakeManifest = (i: {
  readonly raw: string;
  readonly moduleName?: string;
}): Result.Result<LakeManifestLock, VerifierError> => {
  const { raw } = i;
  const moduleName = i.moduleName ?? "lake-manifest.json";
  if (typeof raw !== "string" || Str.trim(raw) === "")
    return manifestErr(moduleName, "lake-manifest.json is empty");
  if (Str.includes("\0")(raw))
    return manifestErr(moduleName, "lake-manifest.json contains NUL byte");
  const parsed = decodeJson(raw);
  if (Result.isFailure(parsed))
    return manifestErr(moduleName, "lake-manifest.json is malformed JSON");
  const root = parsed.success;
  if (hasForbiddenKey(root))
    return manifestErr(
      moduleName,
      "lake-manifest.json contains a prototype-polluting key"
    );
  if (!isRec(root))
    return manifestErr(moduleName, "lake-manifest.json must be an object");
  const { version, packagesDir, packages, name, fixedToolchain } = root;
  if (
    (typeof version !== "string" && typeof version !== "number") ||
    String(version) === ""
  )
    return manifestErr(
      moduleName,
      "lake-manifest.json is missing a valid version"
    );
  if (typeof packagesDir !== "string" || !SAFE_REL_PATH_RE.test(packagesDir))
    return manifestErr(
      moduleName,
      "lake-manifest.json has missing or unsafe packagesDir"
    );
  if (typeof name !== "string" || !SAFE_PKG_NAME_RE.test(name))
    return manifestErr(
      moduleName,
      "lake-manifest.json is missing a valid project name"
    );
  if (fixedToolchain !== undefined && typeof fixedToolchain !== "boolean")
    return manifestErr(
      moduleName,
      "lake-manifest.json fixedToolchain must be boolean"
    );
  if (!Arr.isArray(packages))
    return manifestErr(
      moduleName,
      "lake-manifest.json packages must be an array"
    );
  const seen = new Set<string>();
  const collected: Array<LakeManifestPackage> = [];
  for (let i = 0; i < packages.length; i += 1) {
    const pkgRes = parsePackage(packages[i], i, moduleName);
    if (Result.isFailure(pkgRes)) return Result.fail(pkgRes.failure);
    const pkg = pkgRes.success;
    if (seen.has(pkg.name))
      return manifestErr(
        moduleName,
        `lake-manifest.json contains duplicate package: ${pkg.name}`
      );
    seen.add(pkg.name);
    collected.push(pkg);
  }
  const sorted = Arr.sortWith(collected, (p) => p.name, Order.String);
  const aeneasPackages = Arr.filter(sorted, (p) => p.isAeneas);
  const manifestVersion = String(version);
  const packagesJson: Array<Schema.Json> = Arr.map(sorted, (p) => ({
    name: p.name,
    type: p.type,
    ...(p.url === undefined ? {} : { url: p.url }),
    ...(p.path === undefined ? {} : { path: p.path }),
    ...(p.rev === undefined ? {} : { rev: p.rev }),
    ...(p.inputRev === undefined ? {} : { inputRev: p.inputRev }),
    ...(p.subDir === undefined ? {} : { subDir: p.subDir }),
    inherited: p.inherited,
    isAeneas: p.isAeneas,
  }));
  const manifestDigest = C.sha256Digest(
    C.canonicalJson({
      schemaVersion: LAKE_MANIFEST_LOCK_SCHEMA_VERSION,
      manifestVersion,
      projectName: name,
      packagesDir,
      fixedToolchain: fixedToolchain === true,
      packages: packagesJson,
    })
  );
  return Result.succeed({
    schemaVersion: LAKE_MANIFEST_LOCK_SCHEMA_VERSION,
    manifestVersion,
    projectName: name,
    packagesDir,
    fixedToolchain: fixedToolchain === true,
    packages: sorted,
    aeneasPackages,
    manifestDigest,
  });
};

export const readLakeManifestLock = (
  projectDir: string
): Result.Result<LakeManifestLock, VerifierError> => {
  const checked = Result.try({
    try: () => {
      const realProj = unlinkedPath(projectDir);
      const manifestPath = unlinkedPath(P.join(realProj, "lake-manifest.json"));
      const rel = P.relative(realProj, manifestPath);
      if (rel !== "lake-manifest.json")
        throw mkErr({
          m: "lake-manifest.json",
          msg: "lake-manifest.json escapes projectDir",
          code: "invalid-input",
        });
      return readUtf8Strict(manifestPath);
    },
    catch: (e) =>
      Schema.is(VerifierError)(e)
        ? e
        : mkErr({
            m: "lake-manifest.json",
            msg: `Missing or unreadable lake-manifest.json in ${projectDir}: ${String(e)}`,
            code: "invalid-input",
          }),
  });
  if (Result.isFailure(checked)) return Result.fail(checked.failure);
  return parseLakeManifest({ raw: checked.success });
};

export interface ImportedAxiomRecord {
  readonly name: string;
  readonly moduleName?: string;
}

export interface ImportedAxiomClassification {
  readonly standard: ReadonlyArray<ImportedAxiomRecord>;
  readonly forbidden: ReadonlyArray<ImportedAxiomRecord>;
  readonly custom: ReadonlyArray<ImportedAxiomRecord>;
  readonly refused: boolean;
  readonly summary: string;
}

const formatAxiomRecord = (r: ImportedAxiomRecord): string =>
  r.moduleName === undefined ? r.name : `${r.name} (from ${r.moduleName})`;

const sortAxiomRecords = (xs: ReadonlyArray<ImportedAxiomRecord>) =>
  Arr.sortWith(xs, (r) => `${r.name}\0${r.moduleName ?? ""}`, Order.String);

export const classifyImportedAxioms = (
  axioms: ReadonlyArray<ImportedAxiomRecord>
): ImportedAxiomClassification => {
  const standard: Array<ImportedAxiomRecord> = [];
  const forbidden: Array<ImportedAxiomRecord> = [];
  const custom: Array<ImportedAxiomRecord> = [];
  const seen = new Set<string>();
  for (const ax of axioms) {
    const key = `${ax.name}\0${ax.moduleName ?? ""}`;
    if (seen.has(key)) continue;
    seen.add(key);
    if (isForbiddenKernelAxiom(ax.name)) forbidden.push(ax);
    else if (STD_AX.has(ax.name)) standard.push(ax);
    else custom.push(ax);
  }
  const sStd = sortAxiomRecords(standard);
  const sForb = sortAxiomRecords(forbidden);
  const sCust = sortAxiomRecords(custom);
  const refused = sForb.length > 0 || sCust.length > 0;
  const parts: Array<string> = [];
  if (sForb.length > 0)
    parts.push(
      `forbidden axioms refused: ${Arr.join(Arr.map(sForb, formatAxiomRecord), ", ")}`
    );
  if (sCust.length > 0)
    parts.push(
      `custom imported axioms refused by default: ${Arr.join(Arr.map(sCust, formatAxiomRecord), ", ")}`
    );
  const summary =
    parts.length === 0
      ? "all imported axioms are in the standard allowed set"
      : Arr.join(parts, "; ");
  return {
    standard: sStd,
    forbidden: sForb,
    custom: sCust,
    refused,
    summary,
  };
};
