import { parse } from "@babel/parser";
import * as Arr from "effect/Array";
import * as Rec from "effect/Record";
import * as R from "effect/Result";
import * as Str from "effect/String";

import type { SeamRec } from "../seam-value.ts";
import {
  type ArchSeamFinding,
  type OutcomeUnionDecl,
  type ResourceRegistrySeamDecl,
  type ScopedResourceDecl,
  sortStrings,
} from "./schema.ts";

const TS_PARSE_OPTS = {
  sourceType: "module" as const,
  plugins: ["typescript" as const, "jsx" as const],
  errorRecovery: false,
};

const ERASURE_CALL_RE =
  /^(?:delete|erase|purge|remove|clear|destroy|truncate|drop|unlink|rmdir|wipe)/iu;
const ERASURE_SQL_RE = /\b(?:DELETE\s+FROM|TRUNCATE\s+TABLE|DROP\s+TABLE)\b/iu;

const isRec = (v: unknown): v is SeamRec =>
  typeof v === "object" && v !== null && !Arr.isArray(v);

const staticString = (node: unknown): string | undefined => {
  if (!isRec(node)) return undefined;
  if (node["type"] === "StringLiteral" && typeof node["value"] === "string")
    return node["value"];
  if (
    node["type"] === "TemplateLiteral" &&
    Arr.isArray(node["expressions"]) &&
    node["expressions"].length === 0 &&
    Arr.isArray(node["quasis"]) &&
    node["quasis"].length === 1
  ) {
    const q = node["quasis"][0];
    if (
      isRec(q) &&
      isRec(q["value"]) &&
      typeof q["value"]["cooked"] === "string"
    )
      return q["value"]["cooked"];
  }
  return undefined;
};

interface FunctionUnit {
  readonly label: string;
  readonly node: SeamRec;
}

const isFunctionNode = (node: unknown): node is SeamRec =>
  isRec(node) &&
  (node["type"] === "FunctionDeclaration" ||
    node["type"] === "FunctionExpression" ||
    node["type"] === "ArrowFunctionExpression" ||
    node["type"] === "ObjectMethod" ||
    node["type"] === "ClassMethod");

const functionLabelOf = (
  node: SeamRec,
  enclosingName: string | undefined
): string => {
  if (isRec(node["id"]) && typeof node["id"]["name"] === "string")
    return node["id"]["name"];
  if (isRec(node["key"]) && typeof node["key"]["name"] === "string")
    return node["key"]["name"];
  return enclosingName ?? "<anonymous>";
};

const collectFunctionUnits = (
  program: SeamRec
): ReadonlyArray<FunctionUnit> => {
  const units: Array<FunctionUnit> = [];
  const walk = (node: unknown, enclosingName?: string): void => {
    if (Arr.isArray(node)) {
      for (const item of node) walk(item, enclosingName);
      return;
    }
    if (!isRec(node)) return;
    if (isFunctionNode(node)) {
      units.push({ label: functionLabelOf(node, enclosingName), node });
      return;
    }
    const nextName =
      node["type"] === "VariableDeclarator" &&
      isRec(node["id"]) &&
      typeof node["id"]["name"] === "string"
        ? node["id"]["name"]
        : enclosingName;
    for (const key of Rec.keys(node)) {
      if (key === "loc" || key === "start" || key === "end") continue;
      walk(node[key], nextName);
    }
  };
  walk(program);
  return units;
};

interface UnitFacts {
  readonly touchesResource: boolean;
  readonly hasScopeKey: boolean;
  readonly identifiers: ReadonlySet<string>;
  readonly hasErasureOp: boolean;
}

const analyzeUnit = (
  root: SeamRec,
  resourceName: string,
  scopeKey: string
): UnitFacts => {
  let touchesResource = false;
  let hasScopeKey = false;
  let hasErasureOp = false;
  const identifiers = new Set<string>();
  const resourceWordRe = new RegExp(`\\b${resourceName}\\b`, "u");

  const walk = (node: unknown): void => {
    if (Arr.isArray(node)) {
      for (const item of node) walk(item);
      return;
    }
    if (!isRec(node)) return;
    const t = node["type"];
    if (typeof t === "string" && Str.startsWith("TS")(t)) return;
    if (t === "Identifier" && typeof node["name"] === "string") {
      const name = node["name"];
      identifiers.add(name);
      if (name === resourceName) touchesResource = true;
      if (name === scopeKey) hasScopeKey = true;
    }
    const lit = staticString(node);
    if (lit !== undefined) {
      if (lit === resourceName || resourceWordRe.test(lit)) {
        touchesResource = true;
      }
      if (ERASURE_SQL_RE.test(lit)) {
        hasErasureOp = true;
      }
    }
    if (t === "CallExpression") {
      const callee = node["callee"];
      if (isRec(callee)) {
        if (
          callee["type"] === "Identifier" &&
          typeof callee["name"] === "string" &&
          ERASURE_CALL_RE.test(callee["name"])
        ) {
          hasErasureOp = true;
        } else if (
          callee["type"] === "MemberExpression" &&
          callee["computed"] !== true &&
          isRec(callee["property"]) &&
          typeof callee["property"]["name"] === "string" &&
          ERASURE_CALL_RE.test(callee["property"]["name"])
        ) {
          hasErasureOp = true;
        }
      }
    }
    for (const key of Rec.keys(node)) {
      if (key === "loc" || key === "start" || key === "end") continue;
      walk(node[key]);
    }
  };

  walk(root);
  return { touchesResource, hasScopeKey, identifiers, hasErasureOp };
};

const evaluateResourceAccessFile = (input: {
  readonly file: string;
  readonly source: string;
  readonly resource: ScopedResourceDecl;
  readonly scopeKey: string;
  readonly mode: "read" | "write" | "erasure";
}): string | undefined => {
  const parsed = R.try({
    try: () => parse(input.source, TS_PARSE_OPTS),
    catch: (e) => (e instanceof Error ? e.message : String(e)),
  });
  if (R.isFailure(parsed))
    return `Unable to parse ${input.file}: ${parsed.failure}`;
  const rawProgram: unknown = parsed.success.program;
  if (!isRec(rawProgram))
    return `Unable to inspect AST program for ${input.file}`;
  const units = collectFunctionUnits(rawProgram);
  const targets: ReadonlyArray<FunctionUnit> =
    units.length > 0 ? units : [{ label: "<module>", node: rawProgram }];
  const guardSymbols = input.resource.guard_symbols ?? [];
  let touchedCount = 0;
  let guardedErasureFound = false;

  for (const unit of targets) {
    const facts = analyzeUnit(
      unit.node,
      input.resource.resource_name,
      input.scopeKey
    );
    if (!facts.touchesResource) continue;
    touchedCount += 1;
    const missingGuards = Arr.filter(
      guardSymbols,
      (sym) => !facts.identifiers.has(sym)
    );
    if (input.mode === "erasure") {
      if (
        facts.hasScopeKey &&
        missingGuards.length === 0 &&
        facts.hasErasureOp
      ) {
        guardedErasureFound = true;
      }
    } else {
      if (!facts.hasScopeKey) {
        return `${input.file} (${unit.label}) accesses ${input.resource.kind} '${input.resource.resource_name}' without scope key '${input.scopeKey}'`;
      }
      if (missingGuards.length > 0) {
        return `${input.file} (${unit.label}) accesses ${input.resource.kind} '${input.resource.resource_name}' without required guard(s): ${Arr.join(missingGuards, ", ")}`;
      }
    }
  }

  if (touchedCount === 0) {
    return `${input.file} does not reference ${input.resource.kind} '${input.resource.resource_name}'`;
  }
  if (input.mode === "erasure" && !guardedErasureFound) {
    return `${input.file} does not perform scoped erasure/deletion for ${input.resource.kind} '${input.resource.resource_name}' with '${input.scopeKey}'`;
  }
  return undefined;
};

const keyNameOf = (key: unknown): string | undefined => {
  if (!isRec(key)) return undefined;
  if (key["type"] === "Identifier" && typeof key["name"] === "string")
    return key["name"];
  return staticString(key);
};

const extractUnionVariantsFromAst = (
  source: string,
  unionName: string,
  discriminant: string
): R.Result<ReadonlyArray<string>, string> => {
  const parsed = R.try({
    try: () => parse(source, TS_PARSE_OPTS),
    catch: (e) => (e instanceof Error ? e.message : String(e)),
  });
  if (R.isFailure(parsed)) return R.fail(parsed.failure);
  const variants: Array<string> = [];
  let found = 0;

  const extractMemberLit = (member: unknown): string | undefined => {
    if (!isRec(member)) return undefined;
    if (
      member["type"] === "TSLiteralType" &&
      isRec(member["literal"]) &&
      member["literal"]["type"] === "StringLiteral" &&
      typeof member["literal"]["value"] === "string"
    ) {
      return member["literal"]["value"];
    }
    if (member["type"] === "TSTypeLiteral" && Arr.isArray(member["members"])) {
      for (const prop of member["members"]) {
        if (!isRec(prop) || prop["type"] !== "TSPropertySignature") continue;
        const propName = keyNameOf(prop["key"]);
        if (propName !== discriminant) continue;
        const ann = isRec(prop["typeAnnotation"])
          ? prop["typeAnnotation"]["typeAnnotation"]
          : undefined;
        if (
          isRec(ann) &&
          ann["type"] === "TSLiteralType" &&
          isRec(ann["literal"]) &&
          ann["literal"]["type"] === "StringLiteral" &&
          typeof ann["literal"]["value"] === "string"
        ) {
          return ann["literal"]["value"];
        }
      }
    }
    return undefined;
  };

  const programBody: ReadonlyArray<unknown> = parsed.success.program.body;
  for (const stmt of programBody) {
    if (!isRec(stmt)) continue;
    const decl: unknown =
      stmt["type"] === "ExportNamedDeclaration" ? stmt["declaration"] : stmt;
    if (!isRec(decl)) continue;
    if (
      decl["type"] === "TSTypeAliasDeclaration" &&
      isRec(decl["id"]) &&
      decl["id"]["name"] === unionName
    ) {
      found += 1;
      const ann = decl["typeAnnotation"];
      if (
        isRec(ann) &&
        ann["type"] === "TSUnionType" &&
        Arr.isArray(ann["types"])
      ) {
        for (const branch of ann["types"]) {
          const lit = extractMemberLit(branch);
          if (lit === undefined)
            return R.fail(
              `Union '${unionName}' contains a branch without literal discriminant '${discriminant}'`
            );
          variants.push(lit);
        }
      } else {
        const single = extractMemberLit(ann);
        if (single === undefined)
          return R.fail(
            `Type '${unionName}' is not a discriminated or string-literal union`
          );
        variants.push(single);
      }
    } else if (
      decl["type"] === "TSEnumDeclaration" &&
      isRec(decl["id"]) &&
      decl["id"]["name"] === unionName &&
      isRec(decl["body"]) &&
      Arr.isArray(decl["body"]["members"])
    ) {
      found += 1;
      for (const m of decl["body"]["members"]) {
        if (!isRec(m)) continue;
        const init = m["initializer"];
        if (
          isRec(init) &&
          init["type"] === "StringLiteral" &&
          typeof init["value"] === "string"
        ) {
          variants.push(init["value"]);
        } else if (isRec(m["id"]) && typeof m["id"]["name"] === "string") {
          variants.push(m["id"]["name"]);
        }
      }
    } else if (
      decl["type"] === "VariableDeclaration" &&
      Arr.isArray(decl["declarations"])
    ) {
      for (const d of decl["declarations"]) {
        if (
          !isRec(d) ||
          !isRec(d["id"]) ||
          d["id"]["name"] !== unionName ||
          !isRec(d["init"]) ||
          d["init"]["type"] !== "CallExpression"
        )
          continue;
        const callee = d["init"]["callee"];
        const args = Arr.isArray(d["init"]["arguments"])
          ? d["init"]["arguments"]
          : [];
        if (
          isRec(callee) &&
          callee["type"] === "MemberExpression" &&
          isRec(callee["property"]) &&
          typeof callee["property"]["name"] === "string"
        ) {
          const method = callee["property"]["name"];
          if (
            method === "TaggedUnion" &&
            isRec(args[0]) &&
            args[0]["type"] === "ObjectExpression" &&
            Arr.isArray(args[0]["properties"])
          ) {
            found += 1;
            for (const prop of args[0]["properties"]) {
              if (!isRec(prop) || prop["type"] !== "ObjectProperty") continue;
              const name = keyNameOf(prop["key"]);
              if (name !== undefined) variants.push(name);
            }
          } else if (
            method === "Literals" &&
            isRec(args[0]) &&
            args[0]["type"] === "ArrayExpression" &&
            Arr.isArray(args[0]["elements"])
          ) {
            found += 1;
            for (const elem of args[0]["elements"]) {
              const s = staticString(elem);
              if (s !== undefined) variants.push(s);
            }
          }
        }
      }
    }
  }

  if (found === 0) return R.fail(`Outcome union '${unionName}' not found`);
  if (found > 1) return R.fail(`Ambiguous outcome union '${unionName}'`);
  if (variants.length === 0)
    return R.fail(`Outcome union '${unionName}' has no variants`);
  return R.succeed(Arr.dedupe(variants));
};

const isDiscriminantAccess = (node: unknown, discriminant: string): boolean =>
  isRec(node) &&
  node["type"] === "MemberExpression" &&
  node["computed"] !== true &&
  isRec(node["property"]) &&
  node["property"]["type"] === "Identifier" &&
  node["property"]["name"] === discriminant;

const extractHandledVariantsFromAdapter = (
  source: string,
  discriminant: string,
  knownVariants: ReadonlySet<string>
): R.Result<
  {
    readonly handled: ReadonlySet<string>;
    readonly stale: ReadonlySet<string>;
  },
  string
> => {
  const parsed = R.try({
    try: () => parse(source, TS_PARSE_OPTS),
    catch: (e) => (e instanceof Error ? e.message : String(e)),
  });
  if (R.isFailure(parsed)) return R.fail(parsed.failure);
  const handled = new Set<string>();
  const stale = new Set<string>();

  const recordCase = (lit: string): void => {
    if (knownVariants.has(lit)) handled.add(lit);
    else stale.add(lit);
  };

  const walk = (node: unknown): void => {
    if (Arr.isArray(node)) {
      for (const item of node) walk(item);
      return;
    }
    if (!isRec(node)) return;
    const t = node["type"];
    if (t === "SwitchStatement" && Arr.isArray(node["cases"])) {
      const disc = node["discriminant"];
      const matchesDisc =
        isDiscriminantAccess(disc, discriminant) ||
        (isRec(disc) &&
          disc["type"] === "Identifier" &&
          Arr.some(node["cases"], (c) => {
            const lit = isRec(c) ? staticString(c["test"]) : undefined;
            return lit !== undefined && knownVariants.has(lit);
          }));
      if (matchesDisc) {
        for (const c of node["cases"]) {
          if (!isRec(c) || c["test"] === null) continue;
          const lit = staticString(c["test"]);
          if (lit !== undefined) recordCase(lit);
        }
      }
    }
    if (
      t === "BinaryExpression" &&
      (node["operator"] === "===" || node["operator"] === "==")
    ) {
      if (isDiscriminantAccess(node["left"], discriminant)) {
        const lit = staticString(node["right"]);
        if (lit !== undefined) recordCase(lit);
      } else if (isDiscriminantAccess(node["right"], discriminant)) {
        const lit = staticString(node["left"]);
        if (lit !== undefined) recordCase(lit);
      }
    }
    if (t === "CallExpression") {
      const callee = node["callee"];
      const args = Arr.isArray(node["arguments"]) ? node["arguments"] : [];
      const isMatchTags =
        isRec(callee) &&
        callee["type"] === "MemberExpression" &&
        isRec(callee["property"]) &&
        (callee["property"]["name"] === "tags" ||
          callee["property"]["name"] === "tagsExhaustive");
      if (
        isMatchTags &&
        isRec(args[0]) &&
        args[0]["type"] === "ObjectExpression" &&
        Arr.isArray(args[0]["properties"])
      ) {
        for (const prop of args[0]["properties"]) {
          if (!isRec(prop) || prop["type"] !== "ObjectProperty") continue;
          const name = keyNameOf(prop["key"]);
          if (name !== undefined) recordCase(name);
        }
      }
    }
    for (const key of Rec.keys(node)) {
      if (key === "loc" || key === "start" || key === "end") continue;
      walk(node[key]);
    }
  };

  walk(parsed.success.program);
  return R.succeed({ handled, stale });
};

const evaluateOutcomeUnion = (input: {
  readonly seamName: string;
  readonly union: OutcomeUnionDecl;
  readonly sourceMap: ReadonlyMap<string, string | null>;
  readonly findings: Array<ArchSeamFinding>;
}): void => {
  const { seamName, union, sourceMap, findings } = input;
  const push = (
    code: ArchSeamFinding["code"],
    message: string,
    target?: string
  ) =>
    findings.push({
      code,
      seamKind: "resource-registry",
      seamName,
      ...(target === undefined ? {} : { target }),
      message,
    });

  const defSrc = sourceMap.get(union.definition_file);
  if (defSrc === undefined || defSrc === null) {
    push(
      "missing-source",
      `Missing outcome union definition file: ${union.definition_file}`,
      union.definition_file
    );
    return;
  }
  const astVariantsRes = extractUnionVariantsFromAst(
    defSrc,
    union.name,
    union.discriminant
  );
  if (R.isFailure(astVariantsRes)) {
    push(
      "invalid-outcome-union",
      `${union.definition_file}: ${astVariantsRes.failure}`,
      union.definition_file
    );
    return;
  }
  const astVariants = sortStrings(astVariantsRes.success);
  if (union.variants !== undefined) {
    const declared = sortStrings(Arr.dedupe(union.variants));
    if (Arr.join(declared, "\0") !== Arr.join(astVariants, "\0")) {
      push(
        "outcome-union-drift",
        `Outcome union '${union.name}' declared variants [${Arr.join(declared, ", ")}] disagree with AST variants [${Arr.join(astVariants, ", ")}]`,
        union.definition_file
      );
    }
  }
  const variantSet = new Set(astVariants);
  for (const adapterFile of union.adapter_files) {
    const adapterSrc = sourceMap.get(adapterFile);
    if (adapterSrc === undefined || adapterSrc === null) {
      push(
        "missing-source",
        `Missing outcome adapter file: ${adapterFile}`,
        adapterFile
      );
      continue;
    }
    const inspected = extractHandledVariantsFromAdapter(
      adapterSrc,
      union.discriminant,
      variantSet
    );
    if (R.isFailure(inspected)) {
      push(
        "invalid-outcome-union",
        `Unable to parse adapter ${adapterFile}: ${inspected.failure}`,
        adapterFile
      );
      continue;
    }
    for (const variant of astVariants) {
      if (!inspected.success.handled.has(variant)) {
        push(
          "unhandled-outcome-variant",
          `Adapter ${adapterFile} does not explicitly handle outcome variant '${variant}' of '${union.name}'`,
          adapterFile
        );
      }
    }
    for (const stale of sortStrings([...inspected.success.stale])) {
      push(
        "stale-outcome-variant",
        `Adapter ${adapterFile} handles unknown/stale variant '${stale}' not in '${union.name}'`,
        adapterFile
      );
    }
  }
};

export const evaluateResourceRegistrySeam = (input: {
  readonly decl: ResourceRegistrySeamDecl;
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
      seamKind: "resource-registry",
      seamName: decl.name,
      ...(target === undefined ? {} : { target }),
      message,
    });

  const seenIds = new Set<string>();
  const seenNames = new Set<string>();
  for (const res of decl.resources ?? []) {
    if (seenIds.has(res.id) || seenNames.has(res.resource_name)) {
      push(
        "duplicate-resource",
        `Duplicate scoped resource id '${res.id}' or name '${res.resource_name}'`,
        res.id
      );
      continue;
    }
    seenIds.add(res.id);
    seenNames.add(res.resource_name);

    for (const file of res.read_files) {
      const src = sourceMap.get(file);
      if (src === undefined || src === null) {
        push("missing-source", `Missing read file: ${file}`, file);
        continue;
      }
      const err = evaluateResourceAccessFile({
        file,
        source: src,
        resource: res,
        scopeKey: decl.scope_key,
        mode: "read",
      });
      if (err !== undefined) push("unguarded-resource-read", err, file);
    }

    for (const file of res.write_files) {
      const src = sourceMap.get(file);
      if (src === undefined || src === null) {
        push("missing-source", `Missing write file: ${file}`, file);
        continue;
      }
      const err = evaluateResourceAccessFile({
        file,
        source: src,
        resource: res,
        scopeKey: decl.scope_key,
        mode: "write",
      });
      if (err !== undefined) push("unguarded-resource-write", err, file);
    }

    if (res.erasure_files.length === 0) {
      push(
        "missing-resource-erasure",
        `Scoped ${res.kind} '${res.resource_name}' declares no erasure_files`,
        res.id
      );
    } else {
      for (const file of res.erasure_files) {
        const src = sourceMap.get(file);
        if (src === undefined || src === null) {
          push("missing-source", `Missing erasure file: ${file}`, file);
          continue;
        }
        const err = evaluateResourceAccessFile({
          file,
          source: src,
          resource: res,
          scopeKey: decl.scope_key,
          mode: "erasure",
        });
        if (err !== undefined) push("uncovered-resource-erasure", err, file);
      }
    }
  }

  for (const union of decl.outcome_unions ?? []) {
    evaluateOutcomeUnion({
      seamName: decl.name,
      union,
      sourceMap,
      findings,
    });
  }

  return findings;
};
