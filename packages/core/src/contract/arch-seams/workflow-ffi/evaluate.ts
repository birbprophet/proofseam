import * as R from "effect/Result";
import * as S from "effect/Schema";

import { parseStrictJson } from "../../strict-json.ts";
import { sha256Digest } from "../../text.ts";
import {
  type ArchSeamFinding,
  AssetManifest,
  FfiManifest,
  type ObservedAssetFile,
  type WorkflowFfiSeamDecl,
} from "../schema.ts";
import { extractRustFfiFunctions } from "./rust-ffi.ts";
import { extractTsFfiFunctions, tsFfiOps } from "./ts-ffi.ts";
import { evaluateWorkflowFilters } from "./workflow-filters.ts";

const { compatibleTsFfiType } = tsFfiOps;

export const evaluateWorkflowFfiSeam = (input: {
  readonly decl: WorkflowFfiSeamDecl;
  readonly sourceMap: ReadonlyMap<string, string | null>;
  readonly observedAssets: ReadonlyMap<string, ObservedAssetFile>;
}): ReadonlyArray<ArchSeamFinding> => {
  const { decl, sourceMap, observedAssets } = input;
  const findings: Array<ArchSeamFinding> = [];
  const push = (
    code: ArchSeamFinding["code"],
    message: string,
    target?: string
  ) =>
    findings.push({
      code,
      seamKind: "workflow-ffi",
      seamName: decl.name,
      ...(target === undefined ? {} : { target }),
      message,
    });

  if (decl.workflow_filters !== undefined) {
    evaluateWorkflowFilters({
      wf: decl.workflow_filters,
      sourceMap,
      push,
    });
  }

  if (decl.ffi !== undefined) {
    const ffiRaw = sourceMap.get(decl.ffi.manifest);
    if (ffiRaw === undefined || ffiRaw === null) {
      push(
        "missing-source",
        `Missing FFI manifest: ${decl.ffi.manifest}`,
        decl.ffi.manifest
      );
    } else {
      const parsedJson = parseStrictJson(ffiRaw);
      const decoded = R.isSuccess(parsedJson)
        ? S.decodeUnknownResult(FfiManifest)(parsedJson.success, {
            onExcessProperty: "error",
          })
        : R.fail({ message: parsedJson.failure.message });
      if (R.isFailure(decoded)) {
        push(
          "invalid-ffi-manifest",
          `Invalid FFI manifest ${decl.ffi.manifest}: ${decoded.failure.message}`,
          decl.ffi.manifest
        );
      } else {
        const manifest = decoded.success;
        const seenFnNames = new Set<string>();
        let hasDup = false;
        for (const fn of manifest.functions) {
          if (seenFnNames.has(fn.name)) {
            hasDup = true;
            push(
              "invalid-ffi-manifest",
              `Duplicate FFI function '${fn.name}' in ${decl.ffi.manifest}`,
              decl.ffi.manifest
            );
          }
          seenFnNames.add(fn.name);
        }
        if (!hasDup) {
          for (const binding of decl.ffi.bindings) {
            const bSrc = sourceMap.get(binding.path);
            if (bSrc === undefined || bSrc === null) {
              push(
                "missing-source",
                `Missing FFI binding file: ${binding.path}`,
                binding.path
              );
              continue;
            }
            const extracted =
              binding.lang === "rust"
                ? extractRustFfiFunctions(bSrc)
                : extractTsFfiFunctions(bSrc);
            if (R.isFailure(extracted)) {
              push(
                "invalid-ffi-manifest",
                `Unable to parse ${binding.lang} FFI binding ${binding.path}: ${extracted.failure}`,
                binding.path
              );
              continue;
            }
            for (const fnSpec of manifest.functions) {
              const actual = extracted.success.get(fnSpec.name);
              if (actual === undefined) {
                push(
                  "ffi-missing-symbol",
                  `${binding.lang} binding ${binding.path} is missing FFI symbol '${fnSpec.name}'`,
                  binding.path
                );
                continue;
              }
              if (actual.params.length !== fnSpec.params.length) {
                push(
                  "ffi-arity-mismatch",
                  `FFI symbol '${fnSpec.name}' in ${binding.path} has ${String(actual.params.length)} param(s), expected ${String(fnSpec.params.length)}`,
                  binding.path
                );
                continue;
              }
              for (let i = 0; i < fnSpec.params.length; i += 1) {
                const expectedParam = fnSpec.params[i];
                const actualType = actual.params[i];
                if (expectedParam === undefined || actualType === undefined)
                  continue;
                const expectedType = expectedParam.type;
                const ok =
                  binding.lang === "rust"
                    ? actualType === expectedType
                    : compatibleTsFfiType(expectedType, actualType);
                if (!ok) {
                  push(
                    "ffi-type-mismatch",
                    `FFI symbol '${fnSpec.name}' param ${String(i)} in ${binding.path} has type '${actualType}', expected '${expectedType}'`,
                    binding.path
                  );
                }
              }
              const retOk =
                binding.lang === "rust"
                  ? actual.returns === fnSpec.returns
                  : compatibleTsFfiType(fnSpec.returns, actual.returns);
              if (!retOk) {
                push(
                  "ffi-type-mismatch",
                  `FFI symbol '${fnSpec.name}' return type in ${binding.path} is '${actual.returns}', expected '${fnSpec.returns}'`,
                  binding.path
                );
              }
            }
          }
        }
      }
    }
  }

  if (decl.assets !== undefined) {
    const assetRaw = sourceMap.get(decl.assets.manifest);
    if (assetRaw === undefined || assetRaw === null) {
      push(
        "missing-source",
        `Missing asset manifest: ${decl.assets.manifest}`,
        decl.assets.manifest
      );
    } else {
      const parsedJson = parseStrictJson(assetRaw);
      const decoded = R.isSuccess(parsedJson)
        ? S.decodeUnknownResult(AssetManifest)(parsedJson.success, {
            onExcessProperty: "error",
          })
        : R.fail({ message: parsedJson.failure.message });
      if (R.isFailure(decoded)) {
        push(
          "invalid-asset-manifest",
          `Invalid asset manifest ${decl.assets.manifest}: ${decoded.failure.message}`,
          decl.assets.manifest
        );
      } else {
        const seenIds = new Set<string>();
        const seenPaths = new Set<string>();
        for (const asset of decoded.success.assets) {
          if (seenIds.has(asset.id) || seenPaths.has(asset.path)) {
            push(
              "invalid-asset-manifest",
              `Duplicate asset id '${asset.id}' or path '${asset.path}' in ${decl.assets.manifest}`,
              decl.assets.manifest
            );
            continue;
          }
          seenIds.add(asset.id);
          seenPaths.add(asset.path);
          if (decl.assets.verify_files === false) continue;
          const obs = observedAssets.get(asset.path);
          if (obs !== undefined) {
            if (obs.sha256 !== asset.sha256) {
              push(
                "asset-digest-mismatch",
                `Asset '${asset.id}' (${asset.path}) SHA-256 ${obs.sha256} disagrees with manifest ${asset.sha256}`,
                asset.path
              );
            }
            if (
              obs.byteLength !== asset.byteLength ||
              (asset.maxBytes !== undefined && obs.byteLength > asset.maxBytes)
            ) {
              push(
                "asset-size-mismatch",
                `Asset '${asset.id}' (${asset.path}) byteLength ${String(obs.byteLength)} disagrees with manifest ${String(asset.byteLength)}`,
                asset.path
              );
            }
            continue;
          }
          const textAsset = sourceMap.get(asset.path);
          if (textAsset === undefined || textAsset === null) {
            push(
              "asset-missing",
              `Declared asset '${asset.id}' missing at ${asset.path}`,
              asset.path
            );
            continue;
          }
          const actualSha = sha256Digest(textAsset);
          const actualBytes = new TextEncoder().encode(textAsset).byteLength;
          if (actualSha !== asset.sha256) {
            push(
              "asset-digest-mismatch",
              `Asset '${asset.id}' (${asset.path}) SHA-256 ${actualSha} disagrees with manifest ${asset.sha256}`,
              asset.path
            );
          }
          if (
            actualBytes !== asset.byteLength ||
            (asset.maxBytes !== undefined && actualBytes > asset.maxBytes)
          ) {
            push(
              "asset-size-mismatch",
              `Asset '${asset.id}' (${asset.path}) byteLength ${String(actualBytes)} disagrees with manifest ${String(asset.byteLength)}`,
              asset.path
            );
          }
        }
      }
    }
  }

  return findings;
};
