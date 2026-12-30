import * as fs from "node:fs";
import * as path from "node:path";

import * as C from "@proofseam/core/contract";
import * as W from "@proofseam/core/witness";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as Ord from "effect/Order";
import * as Rec from "effect/Record";
import * as R from "effect/Result";
import * as S from "effect/Schema";
import * as T from "effect/String";

import * as Sh from "./cli-shared.ts";

export const COVERAGE_USAGE = `proofseam coverage [--cwd DIR] [--config PATH] [--specs PATH] [--seam-manifest PATH] [--json]
Scan declared boundary globs in proofseam.json (coverage.boundaries) or a standalone
coverage JSON file for exported TS/JS and Rust symbols with missing or insufficient seams.
Always skips .git, .lake, node_modules, and target directories and refuses symlink escapes,
invalid UTF-8, duplicate JSON keys, prototype-pollution keys, and parse errors.
Maps declared seams from inline coverage.seams, specs.json (mbt/specs covers), and optional
seam manifests (entrypoints/parity).
Exit 0 only when every declared boundary meets minSeams and requiredSeamKinds with no empty
globs or parse errors, 1 on usage/IO/config/symlink error, 2 on blind spots or scan refusals.`;

export const CoverageErrorKind = S.Literals([
  "usage",
  "io",
  "config",
  "schema",
  "encode",
]);
export type CoverageErrorKind = typeof CoverageErrorKind.Type;

export class CoverageCliError extends S.TaggedError<
  CoverageCliError,
  { readonly brand: unique symbol }
>()("CoverageCliError", {
  code: CoverageErrorKind,
  message: S.String,
}) {}

export interface CoverageOptions {
  readonly cwd: string;
  readonly config?: string | undefined;
  readonly specs?: string | undefined;
  readonly seamManifest?: string | undefined;
}

export interface CoverageRunResult {
  readonly report: W.CoverageReport;
  readonly exitCode: number;
}

const FORBIDDEN_KEYS: ReadonlySet<string> = new Set([
  "__proto__",
  "constructor",
  "prototype",
]);

const fail = (code: CoverageErrorKind, message: string) =>
  CoverageCliError.make({ code, message });

const toPosix = (rel: string): string =>
  C.toSourcePath({ path: rel, separator: path.sep });

const findForbiddenKey = (value: unknown): string | undefined => {
  const seen = new Set<unknown>();
  const hits: Array<string> = [];
  const walk = (node: unknown, loc: string): void => {
    if (typeof node !== "object" || node === null) return;
    if (seen.has(node)) return;
    seen.add(node);
    if (A.isArray(node)) {
      for (let i = 0; i < node.length; i += 1) {
        walk(node[i], `${loc}[${String(i)}]`);
      }
      return;
    }
    if (!Sh.isRec(node)) return;
    for (const key of A.sort(Rec.keys(node), Ord.String)) {
      if (FORBIDDEN_KEYS.has(key)) hits.push(`"${key}" at ${loc}`);
      walk(Object.getOwnPropertyDescriptor(node, key)?.value, `${loc}.${key}`);
    }
  };
  walk(value, "$");
  if (hits.length === 0) return undefined;
  const sorted = A.sort(A.dedupe(hits), Ord.String);
  return `Forbidden prototype-pollution key(s): ${A.join(sorted, ", ")}`;
};

const readConfinedOptional = E.fnUntraced(function* (input: {
  readonly cwd: string;
  readonly rawCwd: string;
  readonly explicit: string | undefined;
  readonly fallback: string;
  readonly label: string;
}) {
  const target = input.explicit ?? input.fallback;
  const absTarget = path.resolve(input.cwd, target);
  const rel =
    Sh.insideCwd({ cwd: input.cwd, file: absTarget }) ??
    Sh.insideCwd({
      cwd: input.rawCwd,
      file: path.resolve(input.rawCwd, target),
    });
  if (rel === undefined)
    return yield* fail("config", `${input.label} escapes --cwd: ${target}`);
  const inspected = Sh.inspectUnlinkedPath({
    targetPath: path.resolve(input.cwd, rel),
    kind: "file",
    label: input.label,
  });
  if (R.isFailure(inspected)) return yield* fail("config", inspected.failure);
  if (inspected.success === undefined) {
    if (input.explicit === undefined) return undefined;
    return yield* fail("config", `${input.label} not found: ${target}`);
  }
  const abs = inspected.success;
  const raw = yield* E.try({
    try: () => Sh.readUtf8Strict(abs),
    catch: (e) => fail("io", `${input.label} unreadable: ${Sh.causeMsg(e)}`),
  });
  return { rel: toPosix(rel), raw };
});

const decodeCoverageConfigFromRaw = (
  fileLabel: string,
  raw: string
): R.Result<W.CoverageConfig, CoverageCliError> => {
  const parsed = C.parseStrictJson(raw);
  if (R.isFailure(parsed))
    return R.fail(
      fail("config", `Invalid config ${fileLabel}: ${parsed.failure.message}`)
    );
  const polluted = findForbiddenKey(parsed.success);
  if (polluted !== undefined)
    return R.fail(fail("config", `Invalid config ${fileLabel}: ${polluted}`));
  const asRec = (v: unknown): Record<string, unknown> | undefined =>
    Sh.isRec(v) ? v : undefined;
  const root = asRec(parsed.success);
  if (root === undefined)
    return R.fail(
      fail("config", `Invalid config ${fileLabel}: expected JSON object`)
    );
  if (Rec.has(root, "coverage") || Rec.has(root, "version")) {
    if (!Rec.has(root, "coverage"))
      return R.fail(
        fail(
          "config",
          `Config ${fileLabel} does not declare a coverage section`
        )
      );
    const rest: Record<string, unknown> = {};
    for (const key of Rec.keys(root)) {
      if (key === "coverage") continue;
      rest[key] = root[key];
    }
    const encodedRest = R.try({
      try: () => Sh.encJson(rest),
      catch: () =>
        fail("config", `Invalid config ${fileLabel}: unencodable JSON`),
    });
    if (R.isFailure(encodedRest)) return R.fail(encodedRest.failure);
    const baseRes = C.decodeProofseamConfig(encodedRest.success);
    if (R.isFailure(baseRes))
      return R.fail(
        fail(
          "config",
          `Invalid config ${fileLabel}: ${baseRes.failure.message}`
        )
      );
    const covRes = W.decodeCoverageConfigUnknown(root["coverage"]);
    if (R.isFailure(covRes))
      return R.fail(
        fail(
          "config",
          `Invalid coverage config ${fileLabel}: ${covRes.failure}`
        )
      );
    return R.succeed(covRes.success);
  }
  const standalone = W.decodeCoverageConfigUnknown(root);
  if (R.isFailure(standalone))
    return R.fail(
      fail(
        "config",
        `Invalid coverage config ${fileLabel}: ${standalone.failure}`
      )
    );
  return R.succeed(standalone.success);
};

const isSupportedSource = (file: string): boolean =>
  W.isTsCoverageFile(file) || W.isRustCoverageFile(file);

const collectMatchedSources = E.fnUntraced(function* (
  root: string,
  config: W.CoverageConfig
) {
  const pre = T.endsWith(path.sep)(root) ? root : `${root}${path.sep}`;
  const escapes = (real: string) => real !== root && !T.startsWith(pre)(real);
  const rules = Rec.values(config.boundaries);
  const anyMatches = (rel: string): boolean => {
    for (const rule of rules) {
      if (
        !A.some(rule.include, (glob) =>
          C.matchesSourceGlob({ glob, file: rel })
        )
      )
        continue;
      if (
        A.some(rule.exclude ?? [], (glob) =>
          C.matchesSourceGlob({ glob, file: rel })
        )
      )
        continue;
      return true;
    }
    return false;
  };
  const anyGlobReachesDir = (dirRel: string): boolean => {
    for (const rule of rules) {
      if (
        A.some(rule.include, (glob) =>
          C.sourceGlobReaches({ glob, directory: dirRel })
        )
      )
        return true;
    }
    return false;
  };
  const files = new Map<string, string>();
  const anc = new Set<string>([root]);
  const walk = (dir: string, rel: string): void => {
    const ents = A.sort(
      fs.readdirSync(dir, { withFileTypes: true }),
      Ord.mapInput(Ord.String, (e: fs.Dirent) => e.name)
    );
    for (const ent of ents) {
      if (W.COVERAGE_SKIP_DIRS.has(ent.name)) continue;
      const next = rel === "" ? ent.name : path.join(rel, ent.name);
      const posix = toPosix(next);
      const full = path.join(dir, ent.name);
      if (ent.isDirectory()) {
        walk(full, next);
      } else if (ent.isSymbolicLink()) {
        const st = fs.statSync(full, { throwIfNoEntry: false });
        if (st === undefined) {
          if (isSupportedSource(ent.name) && anyMatches(posix))
            throw new Error(`Dangling symlink matched boundary glob: ${posix}`);
          if (anyGlobReachesDir(posix))
            throw new Error(
              `Dangling symlink reachable by boundary glob: ${posix}`
            );
          continue;
        }
        const real = fs.realpathSync.native(full);
        if (escapes(real)) {
          if (st.isDirectory() && anyGlobReachesDir(posix))
            throw new Error(`Symlinked directory escapes root: ${posix}`);
          if (st.isFile() && isSupportedSource(ent.name) && anyMatches(posix))
            throw new Error(`Symlinked file escapes root: ${posix}`);
          continue;
        }
        if (st.isDirectory()) {
          if (anc.has(real)) {
            if (anyGlobReachesDir(posix))
              throw new Error(`Symlink cycle inside boundary glob: ${posix}`);
            continue;
          }
          anc.add(real);
          walk(full, next);
          anc.delete(real);
        } else if (
          st.isFile() &&
          isSupportedSource(ent.name) &&
          anyMatches(posix)
        ) {
          throw new Error(`Symlinked file matched boundary glob: ${posix}`);
        }
      } else if (
        ent.isFile() &&
        isSupportedSource(ent.name) &&
        anyMatches(posix)
      ) {
        const verified = Sh.requireUnlinkedPath({
          targetPath: full,
          kind: "file",
        });
        if (escapes(verified))
          throw new Error(`Boundary file escapes root: ${posix}`);
        files.set(posix, Sh.readUtf8Strict(verified));
      }
    }
  };
  yield* E.try({
    try: () => walk(root, ""),
    catch: (e) => fail("io", Sh.causeMsg(e)),
  });
  return files;
});

const encCoverageReport = S.encodeEffect(S.fromJsonString(W.CoverageReport));

export const encodeCoverageReport = (report: W.CoverageReport) =>
  encCoverageReport(report).pipe(E.mapError((e) => fail("encode", String(e))));

export const runCoverageReport = E.fn("Proofseam.runCoverageReport")(function* (
  opts: CoverageOptions
): E.fn.Return<CoverageRunResult, CoverageCliError> {
  const rawCwd = path.resolve(opts.cwd);
  if (!Sh.isDir(rawCwd)) return yield* fail("io", `Not a directory: ${rawCwd}`);
  const root = yield* E.try({
    try: () =>
      Sh.requireUnlinkedPath({ targetPath: rawCwd, kind: "directory" }),
    catch: (e) => fail("io", Sh.causeMsg(e)),
  });
  const cfgFile = yield* readConfinedOptional({
    cwd: root,
    rawCwd,
    explicit: opts.config,
    fallback: C.PROOFSEAM_CONFIG_FILE,
    label: "Config",
  });
  if (cfgFile === undefined)
    return yield* fail(
      "config",
      `Config not found: ${C.PROOFSEAM_CONFIG_FILE}`
    );
  const cfgAbs = path.resolve(root, cfgFile.rel);
  const hasToml =
    fs.lstatSync(path.resolve(root, "proofseam.toml"), {
      throwIfNoEntry: false,
    }) !== undefined ||
    fs.lstatSync(path.resolve(path.dirname(cfgAbs), "proofseam.toml"), {
      throwIfNoEntry: false,
    }) !== undefined;
  if (hasToml) {
    const Rl = yield* E.promise(() => import("@proofseam/core/realize"));
    const pair = Rl.validateConfigPairAt({ cwd: root, jsonFile: cfgAbs });
    if (R.isFailure(pair))
      return yield* fail(
        pair.failure.code === "io" ? "io" : "config",
        pair.failure.message
      );
  }
  const configRes = decodeCoverageConfigFromRaw(cfgFile.rel, cfgFile.raw);
  if (R.isFailure(configRes)) return yield* configRes.failure;
  return yield* runCoverageSnapshot({
    root,
    rawCwd,
    opts,
    config: configRes.success,
    configPath: cfgFile.rel,
  });
});
export const runCoverageSnapshot = E.fnUntraced(function* ({
  root,
  rawCwd,
  opts,
  config,
  configPath,
}: {
  root: string;
  rawCwd: string;
  opts: CoverageOptions;
  config: W.CoverageConfig;
  configPath: string;
}) {
  const seams: Array<W.CoverageSeamRef> = [];
  const specsFile = yield* readConfinedOptional({
    cwd: root,
    rawCwd,
    explicit: opts.specs ?? config.specsPath,
    fallback: "specs.json",
    label: "Specs file",
  });
  if (specsFile !== undefined) {
    const parsedSpecs = W.extractSeamsFromSpecsJson(specsFile.raw);
    if (R.isFailure(parsedSpecs))
      return yield* fail("schema", parsedSpecs.failure);
    seams.push(...parsedSpecs.success);
  }

  const manifestTarget = opts.seamManifest ?? config.seamManifestPath;
  let manifestRel: string | null = null;
  if (manifestTarget !== undefined) {
    const manifestFile = yield* readConfinedOptional({
      cwd: root,
      rawCwd,
      explicit: manifestTarget,
      fallback: manifestTarget,
      label: "Seam manifest",
    });
    if (manifestFile === undefined)
      return yield* fail(
        "config",
        `Seam manifest not found: ${manifestTarget}`
      );
    const parsedManifest = W.extractSeamsFromManifestJson(manifestFile.raw);
    if (R.isFailure(parsedManifest))
      return yield* fail("schema", parsedManifest.failure);
    seams.push(...parsedManifest.success);
    manifestRel = manifestFile.rel;
  }

  const files = yield* collectMatchedSources(root, config);
  const report = W.evaluateCoverage({
    config,
    configPath,
    specsPath: specsFile?.rel ?? null,
    seamManifestPath: manifestRel,
    files,
    seams,
  });
  return { report, exitCode: report.ok ? 0 : 2 };
});
