import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as R from "effect/Result";

import { evaluateConfigParitySeamWithSources } from "../../config-parity-seam.ts";
import { canonicalJson } from "../../receipt.ts";
import { parseStrictJson } from "../../strict-json.ts";
import { parseWorkflowYaml } from "../../workflow-yaml.ts";
import {
  type ArchSeamFinding,
  type CrossLangBindingDecl,
  type CrossLangSchemaSeamDecl,
  sortStrings,
} from "../schema.ts";
import { rustWireOps, type WireFieldSpec } from "./rust-wire.ts";
import { structuredWireOps } from "./structured-wire.ts";
import { tsWireOps } from "./ts-wire.ts";

const { extractRustWireSchema } = rustWireOps;
const { extractStructuredWireSchema } = structuredWireOps;
const { extractTsWireSchema } = tsWireOps;

const compatibleWireTypes = (a: string, b: string): boolean => {
  if (a === b) return true;
  if (
    (a === "integer" && b === "number") ||
    (a === "number" && b === "integer")
  )
    return true;
  const arrA = /^array<(.+)>$/u.exec(a)?.[1];
  const arrB = /^array<(.+)>$/u.exec(b)?.[1];
  if (arrA !== undefined && arrB !== undefined)
    return compatibleWireTypes(arrA, arrB);
  return false;
};

const bindingLabel = (b: CrossLangBindingDecl): string =>
  `${b.lang}:${b.path}#${b.symbol ?? b.selector ?? ""}`;

const evaluateWireSchemaSeam = (input: {
  readonly decl: CrossLangSchemaSeamDecl;
  readonly sourceMap: ReadonlyMap<string, string | null>;
}): ReadonlyArray<ArchSeamFinding> => {
  const { decl, sourceMap } = input;
  const findings: Array<ArchSeamFinding> = [];
  const push = (
    code: ArchSeamFinding["code"],
    message: string,
    target?: string
  ) =>
    findings.push({
      code,
      seamKind: "cross-lang-schema",
      seamName: decl.name,
      ...(target === undefined ? {} : { target }),
      message,
    });

  const extracted: Array<{
    readonly binding: CrossLangBindingDecl;
    readonly fields: ReadonlyMap<string, WireFieldSpec>;
  }> = [];

  for (const b of decl.bindings) {
    const src = sourceMap.get(b.path);
    if (src === undefined || src === null) {
      push("missing-source", `Missing source file: ${b.path}`, b.path);
      continue;
    }
    let res: R.Result<ReadonlyArray<WireFieldSpec>, string>;
    if (b.lang === "rust") {
      res = extractRustWireSchema(src, b.symbol ?? "");
    } else if (b.lang === "ts") {
      res = extractTsWireSchema(src, b.symbol ?? "");
    } else if (b.lang === "json") {
      const parsed = parseStrictJson(src);
      res = R.isFailure(parsed)
        ? R.fail(parsed.failure.message)
        : extractStructuredWireSchema(parsed.success, b.selector ?? "");
    } else {
      const parsed = parseWorkflowYaml(src);
      res = R.isFailure(parsed)
        ? R.fail(parsed.failure.message)
        : extractStructuredWireSchema(parsed.success, b.selector ?? "");
    }
    if (R.isFailure(res)) {
      push(
        "cross-lang-extraction-error",
        `${bindingLabel(b)}: ${res.failure}`,
        b.path
      );
      continue;
    }
    const map = new Map<string, WireFieldSpec>();
    for (const f of res.success) map.set(f.name, f);
    extracted.push({ binding: b, fields: map });
  }

  const ref = extracted[0];
  if (ref === undefined) return findings;
  for (let i = 1; i < extracted.length; i += 1) {
    const peer = extracted[i];
    if (peer === undefined) continue;
    const allFields = sortStrings([
      ...new Set([...ref.fields.keys(), ...peer.fields.keys()]),
    ]);
    for (const fieldName of allFields) {
      const rf = ref.fields.get(fieldName);
      const pf = peer.fields.get(fieldName);
      if (rf === undefined) {
        push(
          "cross-lang-schema-field-mismatch",
          `Extra field '${fieldName}' in ${bindingLabel(peer.binding)} missing from ${bindingLabel(ref.binding)}`,
          peer.binding.path
        );
      } else if (pf === undefined) {
        push(
          "cross-lang-schema-field-mismatch",
          `Missing field '${fieldName}' in ${bindingLabel(peer.binding)} expected by ${bindingLabel(ref.binding)}`,
          peer.binding.path
        );
      } else {
        if (rf.optional !== pf.optional) {
          push(
            "cross-lang-schema-field-mismatch",
            `Optionality mismatch on field '${fieldName}' between ${bindingLabel(ref.binding)} (optional=${String(rf.optional)}) and ${bindingLabel(peer.binding)} (optional=${String(pf.optional)})`,
            peer.binding.path
          );
        }
        if (!compatibleWireTypes(rf.wireType, pf.wireType)) {
          push(
            "cross-lang-type-mismatch",
            `Type mismatch on field '${fieldName}': ${bindingLabel(ref.binding)} has '${rf.wireType}' vs ${bindingLabel(peer.binding)} '${pf.wireType}'`,
            peer.binding.path
          );
        }
      }
    }
  }
  return findings;
};

export const evaluateCrossLangSchemaSeam = (input: {
  readonly decl: CrossLangSchemaSeamDecl;
  readonly sourceMap: ReadonlyMap<string, string | null>;
}): ReadonlyArray<ArchSeamFinding> => {
  const { decl, sourceMap } = input;
  const findings: Array<ArchSeamFinding> = [];
  const push = (
    code: ArchSeamFinding["code"],
    message: string,
    target?: string
  ) =>
    findings.push({
      code,
      seamKind: "cross-lang-schema",
      seamName: decl.name,
      ...(target === undefined ? {} : { target }),
      message,
    });

  const seenBindings = new Set<string>();
  for (const b of decl.bindings) {
    const key = bindingLabel(b);
    if (seenBindings.has(key)) {
      push(
        "cross-lang-duplicate-binding",
        `Duplicate cross-lang binding: ${key}`,
        b.path
      );
    }
    seenBindings.add(key);
  }
  if (findings.length > 0) return findings;

  if (decl.kind === "wire-schema") {
    return evaluateWireSchemaSeam(input);
  }

  const paritySources = new Map<string, string | null>();
  const parityBindings: Array<{
    readonly extractor:
      | "rust:const"
      | "rust:enum"
      | "ts:export"
      | "json:jsonpath";
    readonly sourcePath: string;
    readonly selector: string;
  }> = [];

  for (let i = 0; i < decl.bindings.length; i += 1) {
    const b = decl.bindings[i];
    if (b === undefined) continue;
    const raw = sourceMap.get(b.path);
    if (raw === undefined || raw === null) {
      push("missing-source", `Missing source file: ${b.path}`, b.path);
      continue;
    }
    if (b.lang === "yaml") {
      const yamlParsed = parseWorkflowYaml(raw);
      if (R.isFailure(yamlParsed)) {
        push(
          "cross-lang-extraction-error",
          `Invalid YAML in ${b.path}: ${yamlParsed.failure.message}`,
          b.path
        );
        continue;
      }
      const syntheticPath = `${b.path}.yaml-as-json-${String(i)}`;
      paritySources.set(syntheticPath, canonicalJson(yamlParsed.success));
      parityBindings.push({
        extractor: "json:jsonpath",
        sourcePath: syntheticPath,
        selector: b.selector ?? "",
      });
    } else if (b.lang === "json") {
      paritySources.set(b.path, raw);
      parityBindings.push({
        extractor: "json:jsonpath",
        sourcePath: b.path,
        selector: b.selector ?? "",
      });
    } else if (b.lang === "ts") {
      paritySources.set(b.path, raw);
      parityBindings.push({
        extractor: "ts:export",
        sourcePath: b.path,
        selector: b.symbol ?? "",
      });
    } else {
      paritySources.set(b.path, raw);
      parityBindings.push({
        extractor: decl.kind === "enum" ? "rust:enum" : "rust:const",
        sourcePath: b.path,
        selector: b.symbol ?? "",
      });
    }
  }

  if (findings.length > 0) return findings;

  const parityVerdict = evaluateConfigParitySeamWithSources({
    input: {
      schemaVersion: "config-parity-seam/1",
      seamId: decl.name,
      parityTable: [
        {
          symbolId: decl.name,
          ...(decl.ordered === undefined ? {} : { ordered: decl.ordered }),
          ...(decl.wire_enum === true ? { wireEnum: true as const } : {}),
          bindings: parityBindings,
        },
      ],
    },
    sources: Arr.map(
      Arr.sort(
        [...paritySources.entries()],
        Order.mapInput(
          Order.String,
          ([p]: readonly [string, string | null]) => p
        )
      ),
      ([path, content]) => ({ path, content })
    ),
  });

  if (parityVerdict.accepted) return [];
  for (const v of parityVerdict.violations) {
    let code: ArchSeamFinding["code"] = "cross-lang-extraction-error";
    if (v.code === "value-mismatch") code = "cross-lang-value-mismatch";
    else if (v.code === "type-mismatch") code = "cross-lang-type-mismatch";
    push(code, v.message, v.sourcePath);
  }
  return findings;
};
