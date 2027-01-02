import { spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import * as fs from "node:fs";
import * as path from "node:path";
import { pathToFileURL } from "node:url";

import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Rec from "effect/Record";
import * as R from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import * as Sh from "./cli-shared.ts";
import {
  contractGatesFsOps,
  SOURCE_FILE_SIZE_EXCEEDS_CAP_PREFIX,
} from "./contract-gates-fs.ts";

const MAX_ARCH_SEAM_SOURCE_BYTES = C.MAX_ARCH_SEAM_SOURCE_CHARS * 4;
const MAX_ASSET_FILE_BYTES = 16 * 1024 * 1024;
const RUNTIME_PROBE_TIMEOUT_MS = 10_000;

const readConfinedBytes = (
  cwd: string,
  relPath: string,
  maxBytes: number
): R.Result<Buffer, string> => {
  const resolved = contractGatesFsOps.resolveConfined(cwd, relPath);
  if (R.isFailure(resolved)) return R.fail(resolved.failure);
  const { abs, parts, rootCwd } = resolved.success;
  let cur = rootCwd;
  for (let i = 0; i < parts.length; i += 1) {
    cur = path.join(cur, parts[i] ?? "");
    const stRes = R.try({
      try: () => fs.lstatSync(cur, { throwIfNoEntry: false }),
      catch: () => `Unable to read file: ${relPath}`,
    });
    if (R.isFailure(stRes)) return R.fail(stRes.failure);
    const err = contractGatesFsOps.checkConfinedStat(
      stRes.success,
      i,
      parts.length,
      relPath,
      maxBytes
    );
    if (err !== undefined) return R.fail(err);
  }
  return contractGatesFsOps.readFinalBuffer(abs, relPath, maxBytes);
};

const readTextConfined = (
  cwd: string,
  file: string
):
  | { readonly _tag: "ok"; readonly content: string }
  | { readonly _tag: "oversized"; readonly message: string }
  | { readonly _tag: "unreadable" } => {
  const buf = readConfinedBytes(cwd, file, MAX_ARCH_SEAM_SOURCE_BYTES);
  if (R.isFailure(buf)) {
    return Str.startsWith(SOURCE_FILE_SIZE_EXCEEDS_CAP_PREFIX)(buf.failure)
      ? { _tag: "oversized", message: buf.failure }
      : { _tag: "unreadable" };
  }
  const text = Sh.decodeStrictUtf8({ bytes: buf.success, label: file });
  return R.isSuccess(text)
    ? { _tag: "ok", content: text.success }
    : { _tag: "unreadable" };
};

const resolveGitFileCommit = (
  cwd: string,
  relPath: string
): string | undefined => {
  const run = spawnSync("git", ["rev-list", "-1", "HEAD", "--", relPath], {
    cwd,
    encoding: "utf8",
    timeout: 5000,
  });
  if (run.status !== 0) return undefined;
  const sha = Str.trim(run.stdout);
  return /^[0-9a-f]{40}$/u.test(sha) ? sha : undefined;
};

const runLiveCapabilityProbe = (input: {
  readonly cwd: string;
  readonly decl: C.CapabilityIsolationSeamDecl;
}): C.CapabilityRuntimeProbeResult => {
  const resolved = contractGatesFsOps.resolveConfined(
    input.cwd,
    input.decl.entry
  );
  if (R.isFailure(resolved)) {
    return {
      seamName: input.decl.name,
      entry: input.decl.entry,
      ok: false,
      blockedCapabilities: [],
      error: resolved.failure,
    };
  }
  const blockedGlobals: Array<readonly [string, C.ForbiddenCapability]> = [];
  const blockedImports: Array<readonly [string, C.ForbiddenCapability]> = [];
  for (const cap of input.decl.forbid) {
    for (const g of C.CAPABILITY_GLOBAL_MAP[cap]) blockedGlobals.push([g, cap]);
    for (const mod of C.CAPABILITY_IMPORT_MAP[cap])
      blockedImports.push([mod, cap]);
  }
  const entryUrl = pathToFileURL(resolved.success.abs).href;
  const script = [
    'import { registerHooks } from "node:module";',
    `const blockedImports = ${Sh.encJson(blockedImports)};`,
    `const blockedGlobals = ${Sh.encJson(blockedGlobals)};`,
    "const hitCaps = new Set();",
    "const matchImp = (spec) => {",
    "  for (const [prefix, cap] of blockedImports) {",
    '    if (spec === prefix || spec.startsWith(prefix + "/")) return cap;',
    "  }",
    "  return undefined;",
    "};",
    "registerHooks({",
    "  resolve(specifier, context, nextResolve) {",
    "    const cap = matchImp(specifier);",
    "    if (cap !== undefined) {",
    "      hitCaps.add(cap);",
    '      throw new Error("PROOFSEAM_CAPABILITY_BLOCKED:" + cap + ":" + specifier);',
    "    }",
    "    return nextResolve(specifier, context);",
    "  },",
    "});",
    "for (const [name, cap] of blockedGlobals) {",
    '  if (name === "process") continue;',
    "  try {",
    "    Object.defineProperty(globalThis, name, {",
    "      configurable: true,",
    "      enumerable: false,",
    "      get() {",
    "        hitCaps.add(cap);",
    '        throw new Error("PROOFSEAM_CAPABILITY_BLOCKED:" + cap + ":" + name);',
    "      },",
    "    });",
    "  } catch {}",
    "}",
    "try {",
    `  await import(${Sh.encJson(entryUrl)});`,
    "  process.stdout.write(JSON.stringify({ ok: true, blocked: [...hitCaps] }));",
    "} catch (err) {",
    "  const msg = err instanceof Error ? err.message : String(err);",
    "  const m = /^PROOFSEAM_CAPABILITY_BLOCKED:([^:]+):/u.exec(msg);",
    "  if (m && m[1]) hitCaps.add(m[1]);",
    "  process.stdout.write(JSON.stringify({ ok: false, blocked: [...hitCaps], error: msg }));",
    "  process.exitCode = 2;",
    "}",
  ].join("\n");

  const run = spawnSync(
    process.execPath,
    ["--experimental-strip-types", "--input-type=module", "-e", script],
    {
      cwd: input.cwd,
      encoding: "utf8",
      timeout: RUNTIME_PROBE_TIMEOUT_MS,
      env: {
        NODE_NO_WARNINGS: "1",
      },
    }
  );
  if (run.error !== undefined) {
    return {
      seamName: input.decl.name,
      entry: input.decl.entry,
      ok: false,
      blockedCapabilities: [],
      error: `Runtime capability probe failed to execute: ${run.error.message}`,
    };
  }
  const parsed = C.parseStrictJson(Str.trim(run.stdout));
  if (R.isFailure(parsed) || !Sh.isRec(parsed.success)) {
    return {
      seamName: input.decl.name,
      entry: input.decl.entry,
      ok: false,
      blockedCapabilities: [],
      error:
        Str.trim(run.stderr) !== ""
          ? Str.trim(run.stderr)
          : `Runtime capability probe exited with status ${String(run.status)}`,
    };
  }
  const rawBlocked = Arr.isArray(parsed.success["blocked"])
    ? parsed.success["blocked"]
    : [];
  const blockedCapabilities = Arr.filter(
    rawBlocked,
    (c): c is C.ForbiddenCapability => S.is(C.ForbiddenCapability)(c)
  );
  const ok =
    run.status === 0 &&
    parsed.success["ok"] === true &&
    blockedCapabilities.length === 0;
  const errText =
    typeof parsed.success["error"] === "string" &&
    Str.trim(parsed.success["error"]) !== ""
      ? parsed.success["error"]
      : undefined;
  return {
    seamName: input.decl.name,
    entry: input.decl.entry,
    ok,
    blockedCapabilities,
    ...(errText === undefined ? {} : { error: errText }),
  };
};

export const evaluateArchSeamsOnDisk = ({
  cwd,
  raw,
}: {
  readonly cwd: string;
  readonly raw: string;
}): C.ArchSeamsVerdict => {
  const verifiedCwd = contractGatesFsOps.verifyCwd(cwd);
  if (R.isFailure(verifiedCwd)) {
    return C.refuseArchSeams({ message: verifiedCwd.failure });
  }
  const rootCwd = verifiedCwd.success;
  const trimmed = Str.trimStart(raw);
  let toml = raw;
  let suppliedEnv: C.ArchSeamsEnvelopeInput | undefined;
  if (Str.startsWith("{")(trimmed)) {
    const decoded = C.decodeArchSeamsEnvelopeJson(raw);
    if (R.isFailure(decoded)) {
      return C.refuseArchSeams({
        message: `Invalid arch-seams input: ${decoded.failure}`,
      });
    }
    suppliedEnv = decoded.success;
    if (suppliedEnv.sources !== undefined) {
      return C.refuseArchSeams({
        message:
          "Cannot supply inline sources together with --cwd disk sources",
      });
    }
    if (suppliedEnv.observedAssets !== undefined) {
      return C.refuseArchSeams({
        message:
          "Cannot supply observedAssets together with --cwd disk verification",
      });
    }
    if (suppliedEnv.observedCommits !== undefined) {
      return C.refuseArchSeams({
        message:
          "Cannot supply observedCommits together with --cwd disk verification",
      });
    }
    if (suppliedEnv.runtimeProbes !== undefined) {
      return C.refuseArchSeams({
        message:
          "Cannot supply runtimeProbes together with --cwd disk verification",
      });
    }
    toml = suppliedEnv.toml;
  }

  const parsed = C.parseArchSeamsToml({
    source: toml,
    allowTraceDiff: true,
    allowEmpty: false,
  });
  if (R.isFailure(parsed)) {
    return C.refuseArchSeams({
      message: parsed.failure.message,
      code: "invalid-toml",
    });
  }
  const manifest = parsed.success;
  const sourcePaths = C.archSeamsSourcePaths(manifest);
  if (sourcePaths.length > C.MAX_ARCH_SEAM_SOURCES) {
    return C.refuseArchSeams({
      message: `Sources count ${String(sourcePaths.length)} exceeds limit ${String(C.MAX_ARCH_SEAM_SOURCES)}`,
      code: "oversized-source",
    });
  }

  const sources: Array<C.ArchSeamSource> = [];
  const sourceContentByPath = new Map<string, string>();
  for (const file of sourcePaths) {
    const outcome = readTextConfined(rootCwd, file);
    if (outcome._tag === "oversized") {
      return C.refuseArchSeams({
        message: outcome.message,
        code: "oversized-source",
      });
    }
    const content = outcome._tag === "ok" ? outcome.content : null;
    if (content !== null) sourceContentByPath.set(file, content);
    sources.push({ path: file, content });
  }

  const observedAssets: Array<C.ObservedAssetFile> = [];
  const seenAssets = new Set<string>();
  for (const wf of manifest.workflowFfis) {
    if (wf.assets === undefined || wf.assets.verify_files === false) continue;
    const manifestText = sourceContentByPath.get(wf.assets.manifest);
    if (manifestText === undefined) continue;
    const parsedJson = C.parseStrictJson(manifestText);
    if (R.isFailure(parsedJson)) continue;
    const decoded = S.decodeUnknownResult(C.AssetManifest)(parsedJson.success, {
      onExcessProperty: "error",
    });
    if (R.isFailure(decoded)) continue;
    for (const entry of decoded.success.assets) {
      if (seenAssets.has(entry.path)) continue;
      seenAssets.add(entry.path);
      const bytesRes = readConfinedBytes(
        rootCwd,
        entry.path,
        MAX_ASSET_FILE_BYTES
      );
      if (R.isFailure(bytesRes)) continue;
      const digest = `sha256:${createHash("sha256").update(bytesRes.success).digest("hex")}`;
      if (S.is(C.Sha256Digest)(digest)) {
        observedAssets.push({
          path: entry.path,
          sha256: digest,
          byteLength: bytesRes.success.byteLength,
        });
      }
    }
  }

  const commitEntries = new Map<string, string>();
  for (const twin of manifest.specCodeTwins) {
    if (twin.synced_commit !== undefined && !commitEntries.has(twin.code)) {
      const sha = resolveGitFileCommit(rootCwd, twin.code);
      if (sha !== undefined) commitEntries.set(twin.code, sha);
    }
  }

  const runtimeProbes: Array<C.CapabilityRuntimeProbeResult> = [];
  for (const capSeam of manifest.capabilityIsolations) {
    runtimeProbes.push(runLiveCapabilityProbe({ cwd: rootCwd, decl: capSeam }));
  }

  return C.evaluateArchSeamsWithSources({
    toml,
    sources,
    observedCommits: Rec.fromEntries([...commitEntries.entries()]),
    twinReceipts: suppliedEnv?.twinReceipts,
    spockTraces: suppliedEnv?.spockTraces,
    runtimeProbes,
    observedAssets,
    allowTraceDiff: true,
  });
};
